import QumProofs.EnvelopeSpec
import QumProofs.StreamSpec
import QumProofs.Fips204

namespace QumV3

def recordLimit : Nat := 2^24
def frame (i len : Nat) : Option Bool :=
  if i < recordLimit ∧ len ≤ 65536 ∧ (len < 65536 ∨ i+1 < recordLimit)
  then some (len < 65536) else none

def sealRecord (key hh : Bytes) (i : Nat) (msg : Bytes) : Option Bytes := do
  let last ← frame i msg.length
  let lenBytes := u32 msg.length
  return lenBytes ++ RFC8439.sealAEAD key (Spec.nonce i last) (hh ++ lenBytes) msg

def sealRecords (key hh : Bytes) (i : Nat) (data : Bytes) : Option (List Bytes) := do
  let r ← sealRecord key hh i (data.take 65536)
  if data.length < 65536 then return [r]
  else return r :: (← sealRecords key hh (i+1) (data.drop 65536))
termination_by data.length
decreasing_by simp; omega

structure Payload where
  plaintext : Bytes
  records : List Bytes
  trailer : Bytes
  deriving DecidableEq

def openRecords (key hh : Bytes) (i : Nat) (bytes : Bytes) : Option Payload := do
  if h : bytes.length < 20 then none else
    let lenBytes := bytes.take 4
    let len := lenBytes.foldl (fun a b => 256*a+b) 0
    let last ← frame i len
    let width := len+20
    guard (width ≤ bytes.length)
    let plain ← RFC8439.openAEAD key (Spec.nonce i last) (hh ++ lenBytes) ((bytes.drop 4).take (len+16))
    let record := bytes.take width
    let rest := bytes.drop width
    if last then return ⟨plain,[record],rest⟩ else
      let more ← openRecords key hh (i+1) rest
      return ⟨plain ++ more.plaintext,record :: more.records,more.trailer⟩
termination_by bytes.length
decreasing_by simp [*]; omega

def transcript (records : List Bytes) := Fips202.sha3_512 (domain "QUM-v3 payload transcript" ++ records.flatten)
def signedMessage (hh t : Bytes) := domain "QUM-v3 signed envelope" ++ hh ++ t
def signContext := "QUM-v3 file signature".toList.map Char.toNat

def sigSet : Nat → Option Fips204.ParameterSet
  | 0x101 => some .mlDsa65 | 0x102 => some .mlDsa87 | _ => none

def slhSigSet : Nat → Option Fips205.ParameterSet
  | 0x103 => some .shake128s | 0x104 => some .shake192s | 0x105 => some .shake256s
  | _ => none

def compositeContext := "QUM-v3 composite signature".toList.map Char.toNat
def compositeMessage (message : Bytes) :=
  domain "QUM-v3 composite signature" ++ u16 0x106 ++ message

def signature (sigAlg : Nat) (sk rnd hh : Bytes) (records : List Bytes) : Option Bytes := do
  if sigAlg == 0 then return [] else
    let set ← sigSet sigAlg
    Fips204.sign set sk (signedMessage hh (transcript records)) signContext rnd

def signatureWithProfiles (sigAlg : Nat) (sk rnd : Bytes) (extra : Option Bytes)
    (hh : Bytes) (records : List Bytes) : Option Bytes := do
  let m := signedMessage hh (transcript records)
  if let some set := slhSigSet sigAlg then
    Fips205.sign set sk m signContext (some (rnd.take set.params.n))
  else if sigAlg == 0x106 then
    let hedge ← extra
    let msg := compositeMessage m
    let ms ← Fips204.sign .mlDsa87 (sk.take 4896) msg compositeContext rnd
    let ss ← Fips205.sign .shake256s (sk.drop 4896) msg compositeContext (some hedge)
    return ms ++ ss
  else signature sigAlg sk rnd hh records

private def verifyMlDsa (id : Nat) (pk m sig : Bytes) : Bool :=
  match sigSet id with
  | some set => Fips204.verify set pk m signContext sig
  | none => false

private def verifySignature (id : Nat) (pk m sig : Bytes) : Bool :=
  if let some set := slhSigSet id then Fips205.verify set pk m signContext sig
  else if id == 0x106 then
    let msg := compositeMessage m
    Fips204.verify .mlDsa87 (pk.take 2592) msg compositeContext (sig.take 4627) &&
      Fips205.verify .shake256s (pk.drop 2592) msg compositeContext (sig.drop 4627)
  else verifyMlDsa id pk m sig

/-- The pin comes from the caller and the trailer comprises all bytes through EOF. -/
private def verifiedUsing (verify : Nat → Bytes → Bytes → Bytes → Bool)
    (h : Header) (hh : Bytes) (p : Payload) (pin : Option (KeyAlgorithm × Bytes))
    (requireSignature : Bool) : Bool := Id.run do
  if h.metadata.sigId == 0 then return !requireSignature && p.trailer.isEmpty
  let some (alg,pk) := pin | return false
  return h.metadata.sigId == alg.id && h.metadata.sender == fingerprint alg pk &&
    sigWidth h.metadata.sigId == some p.trailer.length &&
    verify h.metadata.sigId pk (signedMessage hh (transcript p.records)) p.trailer

/-- ML-DSA reader specialization for the original signed-release contract. -/
def verified := verifiedUsing verifyMlDsa
def verifiedWithSignatures := verifiedUsing verifySignature

/-- Staging releases the plaintext exactly when all record opens and footer verification succeeded. -/
private def releaseUsing (verify : Header → Bytes → Payload → Option (KeyAlgorithm × Bytes) → Bool → Bool)
    (h : Header) (hh : Bytes) (pin : Option (KeyAlgorithm × Bytes)) (required : Bool)
    (opened : Option Payload) : Option Bytes := do
  let p ← opened
  guard (verify h hh p pin required)
  return p.plaintext

def release := releaseUsing verified
def releaseWithSignatures := releaseUsing verifiedWithSignatures

private theorem release_using_iff (verify) (h : Header) (hh : Bytes)
    (pin : Option (KeyAlgorithm × Bytes)) (required : Bool)
    (opened : Option Payload) (bytes : Bytes) :
    releaseUsing verify h hh pin required opened = some bytes ↔ ∃ p, opened = some p ∧
      verify h hh p pin required = true ∧ p.plaintext = bytes := by
  cases opened with
  | none => simp [releaseUsing]
  | some p =>
    cases hv : verify h hh p pin required <;> simp [releaseUsing, hv]

theorem release_iff (h : Header) (hh : Bytes) (pin : Option (KeyAlgorithm × Bytes)) (required : Bool)
    (opened : Option Payload) (bytes : Bytes) :
    release h hh pin required opened = some bytes ↔ ∃ p, opened = some p ∧
      verified h hh p pin required = true ∧ p.plaintext = bytes :=
  release_using_iff verified h hh pin required opened bytes

private theorem verified_signed {verify h hh p pin required} (hs : h.metadata.sigId ≠ 0)
    (hv : verifiedUsing verify h hh p pin required = true) :
    ∃ alg pk, pin = some (alg,pk) ∧ h.metadata.sigId = alg.id ∧
      h.metadata.sender = fingerprint alg pk ∧ sigWidth h.metadata.sigId = some p.trailer.length ∧
      verify h.metadata.sigId pk (signedMessage hh (transcript p.records)) p.trailer = true := by
  cases pin with
  | none => simp [verifiedUsing,hs] at hv
  | some pair =>
    obtain ⟨alg,pk⟩ := pair
    simp [verifiedUsing,hs] at hv
    exact ⟨alg,pk,rfl,hv.1.1.1,hv.1.1.2,hv.1.2,hv.2⟩

/-- A successful signed release identifies a trusted pin, the exact authenticated
    records parsed from the input, and the signature occupying the entire trailer. -/
theorem signed_release_requires (h : Header) (key hh file : Bytes)
    (pin : Option (KeyAlgorithm × Bytes)) (required : Bool) (plain : Bytes)
    (hs : h.metadata.sigId ≠ 0)
    (hr : release h hh pin required (openRecords key hh 0 file) = some plain) :
    ∃ p alg pk set, openRecords key hh 0 file = some p ∧ pin = some (alg,pk) ∧
      sigSet h.metadata.sigId = some set ∧ h.metadata.sigId = alg.id ∧
      h.metadata.sender = fingerprint alg pk ∧ sigWidth h.metadata.sigId = some p.trailer.length ∧
      Fips204.verify set pk (signedMessage hh (transcript p.records)) signContext p.trailer = true ∧
      p.plaintext = plain := by
  obtain ⟨p,hp,hv,hplain⟩ := (release_iff ..).mp hr
  obtain ⟨alg,pk,hpin,hid,hfp,hw,hverify⟩ := verified_signed (verify := verifyMlDsa) hs hv
  cases hset : sigSet h.metadata.sigId with
  | none => simp [verifyMlDsa,hset] at hverify
  | some set =>
    exact ⟨p,alg,pk,set,hp,hpin,rfl,hid,hfp,hw,by simpa [verifyMlDsa,hset] using hverify,hplain⟩

theorem slhdsa_release_requires (h : Header) (key hh file : Bytes)
    (pin : Option (KeyAlgorithm × Bytes)) (required : Bool) (plain : Bytes)
    (set : Fips205.ParameterSet) (hs : slhSigSet h.metadata.sigId = some set)
    (hr : releaseWithSignatures h hh pin required (openRecords key hh 0 file) = some plain) :
    ∃ p alg pk, openRecords key hh 0 file = some p ∧ pin = some (alg,pk) ∧
      h.metadata.sigId = alg.id ∧ h.metadata.sender = fingerprint alg pk ∧
      sigWidth h.metadata.sigId = some p.trailer.length ∧
      Fips205.verify set pk (signedMessage hh (transcript p.records)) signContext p.trailer = true ∧
      p.plaintext = plain := by
  have nonzero : h.metadata.sigId ≠ 0 := by
    intro hz
    simp [hz,slhSigSet] at hs
  obtain ⟨p,hp,hv,hplain⟩ := (release_using_iff verifiedWithSignatures ..).mp hr
  obtain ⟨alg,pk,hpin,hid,hfp,hw,hverify⟩ := verified_signed (verify := verifySignature) nonzero hv
  exact ⟨p,alg,pk,hp,hpin,hid,hfp,hw,by simpa [verifySignature,hs] using hverify,hplain⟩

/-- Both component checks use the same domain, ID and parsed ciphertext transcript. -/
theorem composite_release_requires (h : Header) (key hh file : Bytes)
    (pin : Option (KeyAlgorithm × Bytes)) (required : Bool) (plain : Bytes)
    (hs : h.metadata.sigId = 0x106)
    (hr : releaseWithSignatures h hh pin required (openRecords key hh 0 file) = some plain) :
    ∃ p pk, openRecords key hh 0 file = some p ∧ pin = some (.mldsa87SlhDsaShake256s,pk) ∧
      h.metadata.sender = fingerprint .mldsa87SlhDsaShake256s pk ∧ p.trailer.length = 34419 ∧
      (let msg := compositeMessage (signedMessage hh (transcript p.records))
       Fips204.verify .mlDsa87 (pk.take 2592) msg compositeContext (p.trailer.take 4627) = true ∧
       Fips205.verify .shake256s (pk.drop 2592) msg compositeContext (p.trailer.drop 4627) = true) ∧
      p.plaintext = plain := by
  obtain ⟨p,hp,hv,hplain⟩ := (release_using_iff verifiedWithSignatures ..).mp hr
  obtain ⟨alg,pk,hpin,hid,hfp,hw,hverify⟩ :=
    verified_signed (verify := verifySignature) (by simp [hs]) hv
  have halg : alg = .mldsa87SlhDsaShake256s := by cases alg <;> simp_all [KeyAlgorithm.id]
  subst alg
  exact ⟨p,pk,hp,hpin,hfp,by simpa [hs,sigWidth,eq_comm] using hw,
    by simpa [verifySignature,hs,slhSigSet] using hverify,hplain⟩

theorem final_cap (n : Nat) : frame (recordLimit-1) n = some true ↔ n < 65536 := by
  simp [frame,recordLimit]; omega

end QumV3
