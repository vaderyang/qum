import QumProofs.RecordSpec

namespace QumV3

/-- Enrolling a sender in the local trust store requires a signature. -/
structure ReadPolicy where
  minimumVersion : Nat
  suites : List Nat
  kems : List Nat
  requireSignature : Bool
  senders : List (KeyAlgorithm × Bytes)

def ReadPolicy.requiresSignature (p : ReadPolicy) : Bool :=
  p.requireSignature || !p.senders.isEmpty

def ReadPolicy.permitsV2 (p : ReadPolicy) : Bool :=
  p.minimumVersion ≤ 2 && !p.requiresSignature && p.kems.contains KeyAlgorithm.xwing.id

def ReadPolicy.permitsV3 (p : ReadPolicy) (h : Header) : Bool :=
  p.minimumVersion ≤ 3 && p.suites.contains suite &&
    h.stanzas.all (fun s => p.kems.contains s.alg.id) && (!p.requiresSignature || h.metadata.sigId != 0)

def ReadPolicy.pin (p : ReadPolicy) (h : Header) : Option (KeyAlgorithm × Bytes) :=
  p.senders.find? fun (alg,pk) => (sigWidth h.metadata.sigId).isSome &&
    alg.id == h.metadata.sigId && fingerprint alg pk == h.metadata.sender

/-- Dispatch the received magic exactly once. A selected reader receives the bytes after the magic. -/
def dispatch {α : Type} (p : ReadPolicy) (wire : Bytes) (v2 v3 : Bytes → Option α) : Option α :=
  let tag := wire.take 4
  if tag == magic then v3 (wire.drop 4)
  else if tag == Spec.magic && p.permitsV2 then v2 (wire.drop 4)
  else none

theorem v3_dispatch {α : Type} (p : ReadPolicy) (rest : Bytes) (v2 v3 : Bytes → Option α) :
    dispatch p (magic ++ rest) v2 v3 = v3 rest := by
  simp [dispatch,magic]

theorem v2_dispatch {α : Type} (p : ReadPolicy) (rest : Bytes) (v2 v3 : Bytes → Option α) :
    dispatch p (Spec.magic ++ rest) v2 v3 = (if p.permitsV2 then v2 rest else none) := by
  simp [dispatch,magic,Spec.magic]

private theorem required_with_pins (p : ReadPolicy) (pins : p.senders ≠ []) :
    p.requiresSignature = true := by
  cases hs : p.senders with
  | nil => exact (pins hs).elim
  | cons => simp [ReadPolicy.requiresSignature, hs]

theorem pinned_v2_dispatch {α : Type} (p : ReadPolicy) (pins : p.senders ≠ [])
    (rest : Bytes) (v2 v3 : Bytes → Option α) :
    dispatch p (Spec.magic ++ rest) v2 v3 = none := by
  simp [v2_dispatch, ReadPolicy.permitsV2, required_with_pins p pins]

def headerWidth (wire : Bytes) := ((wire.drop 6).take 4).foldl (fun a b => 256*a+b) 0

/-- Strict, whole-file suite-1 reader with caller-selected policy and decapsulation. -/
private def openEnvelopeUsing (finish : Header → Bytes → Option (KeyAlgorithm × Bytes) →
    Bool → Option Payload → Option Bytes)
    (p : ReadPolicy) (alg : KeyAlgorithm) (fp : Bytes) (decap : Bytes → Option Bytes)
    (wire : Bytes) : Option Bytes := do
  let n := headerWidth wire
  guard (174 ≤ n && n ≤ 65536 && n ≤ wire.length)
  let raw := wire.take n
  let h ← parseHeader raw
  guard (p.permitsV3 h)
  let key ← authenticate alg fp decap h
  let hh := headerHash raw
  finish h hh (p.pin h) p.requiresSignature (openRecords (payloadKey key hh) hh 0 (wire.drop n))

/-- The original ML-DSA reader specialization. -/
def openEnvelope := openEnvelopeUsing release
def openEnvelopeWithSignatures := openEnvelopeUsing releaseWithSignatures

/-- A policy with pins releases only after one enrolled key verifies the complete signed file. -/
theorem pinned_release_requires (p : ReadPolicy) (pins : p.senders ≠ []) (alg : KeyAlgorithm)
    (fp : Bytes) (decap : Bytes → Option Bytes) (wire plain : Bytes)
    (released : openEnvelope p alg fp decap wire = some plain) :
    let n := headerWidth wire
    let raw := wire.take n
    let hh := headerHash raw
    ∃ h key payload signer pk set, parseHeader raw = some h ∧
      authenticate alg fp decap h = some key ∧
      openRecords (payloadKey key hh) hh 0 (wire.drop n) = some payload ∧
      (signer, pk) ∈ p.senders ∧ sigSet h.metadata.sigId = some set ∧
      h.metadata.sigId = signer.id ∧ h.metadata.sender = fingerprint signer pk ∧
      sigWidth h.metadata.sigId = some payload.trailer.length ∧
      Fips204.verify set pk (signedMessage hh (transcript payload.records)) signContext
        payload.trailer = true ∧ payload.plaintext = plain := by
  simp only [openEnvelope, openEnvelopeUsing, Option.bind_eq_bind, Option.bind_eq_some_iff] at released
  obtain ⟨_, _, h, hparse, _, hpolicy, key, hkey, hr⟩ := released
  have allowed : p.permitsV3 h = true := by
    cases htest : p.permitsV3 h with
    | true => rfl
    | false => simp [guard, htest] at hpolicy
  have signed : h.metadata.sigId ≠ 0 := by
    intro zero
    simp [ReadPolicy.permitsV3, required_with_pins p pins, zero] at allowed
  obtain ⟨payload, signer, pk, set, hrecords, hpin, hset, hsig, hfp, hwidth, hverify, hplain⟩ :=
    signed_release_requires h _ _ _ _ _ plain signed hr
  exact ⟨h, key, payload, signer, pk, set, hparse, hkey, hrecords,
    List.mem_of_find?_eq_some hpin, hset, hsig, hfp, hwidth, hverify, hplain⟩

private theorem open_with_signatures_trace (p : ReadPolicy) (alg : KeyAlgorithm)
    (fp : Bytes) (decap : Bytes → Option Bytes) (wire plain : Bytes) (h : Header)
    (parsed : parseHeader (wire.take (headerWidth wire)) = some h)
    (released : openEnvelopeWithSignatures p alg fp decap wire = some plain) :
    let n := headerWidth wire
    let hh := headerHash (wire.take n)
    ∃ key, authenticate alg fp decap h = some key ∧
      releaseWithSignatures h hh (p.pin h) p.requiresSignature
        (openRecords (payloadKey key hh) hh 0 (wire.drop n)) = some plain := by
  simp only [openEnvelopeWithSignatures, openEnvelopeUsing, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at released
  obtain ⟨_, _, hdr, hparse, _, _, key, hkey, hr⟩ := released
  rw [parsed] at hparse
  cases hparse
  exact ⟨key,hkey,hr⟩

theorem pinned_slhdsa_release_requires (p : ReadPolicy) (alg : KeyAlgorithm)
    (fp : Bytes) (decap : Bytes → Option Bytes) (wire plain : Bytes) (h : Header)
    (parsed : parseHeader (wire.take (headerWidth wire)) = some h)
    (set : Fips205.ParameterSet) (hs : slhSigSet h.metadata.sigId = some set)
    (released : openEnvelopeWithSignatures p alg fp decap wire = some plain) :
    let n := headerWidth wire
    let hh := headerHash (wire.take n)
    ∃ key payload signer pk, authenticate alg fp decap h = some key ∧
      openRecords (payloadKey key hh) hh 0 (wire.drop n) = some payload ∧
      (signer,pk) ∈ p.senders ∧ h.metadata.sigId = signer.id ∧
      h.metadata.sender = fingerprint signer pk ∧ sigWidth h.metadata.sigId = some payload.trailer.length ∧
      Fips205.verify set pk (signedMessage hh (transcript payload.records)) signContext
        payload.trailer = true ∧ payload.plaintext = plain := by
  obtain ⟨key,hkey,hr⟩ := open_with_signatures_trace p alg fp decap wire plain h parsed released
  obtain ⟨payload,signer,pk,hrecords,hpin,hid,hfp,hw,hverify,hplain⟩ :=
    slhdsa_release_requires h _ _ _ _ _ plain set hs hr
  exact ⟨key,payload,signer,pk,hkey,hrecords,List.mem_of_find?_eq_some hpin,hid,hfp,hw,hverify,hplain⟩

theorem pinned_composite_release_requires (p : ReadPolicy) (alg : KeyAlgorithm)
    (fp : Bytes) (decap : Bytes → Option Bytes) (wire plain : Bytes) (h : Header)
    (parsed : parseHeader (wire.take (headerWidth wire)) = some h)
    (hs : h.metadata.sigId = 0x106)
    (released : openEnvelopeWithSignatures p alg fp decap wire = some plain) :
    let n := headerWidth wire
    let hh := headerHash (wire.take n)
    ∃ key payload pk, authenticate alg fp decap h = some key ∧
      openRecords (payloadKey key hh) hh 0 (wire.drop n) = some payload ∧
      (.mldsa87SlhDsaShake256s,pk) ∈ p.senders ∧
      h.metadata.sender = fingerprint .mldsa87SlhDsaShake256s pk ∧ payload.trailer.length = 34419 ∧
      (let msg := compositeMessage (signedMessage hh (transcript payload.records))
       Fips204.verify .mlDsa87 (pk.take 2592) msg compositeContext (payload.trailer.take 4627) = true ∧
       Fips205.verify .shake256s (pk.drop 2592) msg compositeContext (payload.trailer.drop 4627) = true) ∧
      payload.plaintext = plain := by
  obtain ⟨key,hkey,hr⟩ := open_with_signatures_trace p alg fp decap wire plain h parsed released
  obtain ⟨payload,pk,hrecords,hpin,hfp,hw,hverify,hplain⟩ :=
    composite_release_requires h _ _ _ _ _ plain hs hr
  exact ⟨key,payload,pk,hkey,hrecords,List.mem_of_find?_eq_some hpin,hfp,hw,hverify,hplain⟩

end QumV3
