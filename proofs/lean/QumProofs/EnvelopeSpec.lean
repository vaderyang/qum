import QumProofs.KeySpec
import QumProofs.Rfc8439
import QumProofs.ExecPrims

namespace QumV3

def suite := 1
def z12 : Bytes := List.replicate 12 0
def magic : Bytes := [0x51,0x55,0x4d,3]
def kemWidth : KeyAlgorithm → Option Nat
  | .xwing => some 1120 | .mlkem1024 => some 1568 | _ => none

def sigWidth : Nat → Option Nat
  | 0 => some 0 | 0x101 => some 3309 | 0x102 => some 4627
  | 0x103 => some 7856 | 0x104 => some 16224 | 0x105 => some 29792 | 0x106 => some 34419
  | _ => none

structure Metadata where
  id : Bytes
  sigId : Nat
  sender : Bytes
  deriving DecidableEq
structure Recipient where
  alg : KeyAlgorithm
  fp : Bytes
  enc : Bytes
  shared : Bytes
structure Stanza where
  alg : KeyAlgorithm
  enc : Bytes
  wrap : Bytes
  deriving DecidableEq
structure Header where
  metadata : Metadata
  commitment : Bytes
  stanzas : List Stanza
  audience : Bytes
  mac : Bytes
  deriving DecidableEq

def commitment (id key : Bytes) := Fips202.sha3_512 (domain "QUM-v3 file key commitment" ++ u16 suite ++ id ++ key)
def descriptor (alg : KeyAlgorithm) (enc : Bytes) := u16 alg.id ++ u16 enc.length ++ enc
def Stanza.encode (s : Stanza) := descriptor s.alg s.enc ++ s.wrap
def Header.len (h : Header) := 174 + (h.stanzas.flatMap Stanza.encode).length + h.audience.length + 64
def Header.preamble (h : Header) :=
  magic ++ u16 suite ++ u32 h.len ++ u16 h.stanzas.length ++ u16 h.metadata.sigId ++
    h.metadata.id ++ h.metadata.sender ++ h.commitment
def Header.core (h : Header) := Fips202.sha3_512 (domain "QUM-v3 header core" ++ h.preamble ++
  h.stanzas.flatMap (fun s => descriptor s.alg s.enc))
def Header.body (h : Header) := h.preamble ++ h.stanzas.flatMap Stanza.encode ++ h.audience
def Header.encode (h : Header) := h.body ++ h.mac
def headerMac (key body : Bytes) := HmacSha3.mac key (domain "QUM-v3 header mac" ++ body)
def headerHash (raw : Bytes) := Fips202.sha3_512 (domain "QUM-v3 header hash" ++ raw)
def derive (k : Bytes) (label : String) (ctx : Bytes) := (HmacSha3.mac k (domain label ++ ctx)).take 32
def payloadKey (k hh : Bytes) := derive k "QUM-v3 payload key" hh
def context (c : Bytes) (i : Nat) (alg : KeyAlgorithm) (fp : Bytes) := c ++ u16 i ++ u16 alg.id ++ fp
def wrapKey (ss ctx : Bytes) := derive ss "QUM-v3 stanza key" ctx
def wrapAad (ctx : Bytes) := domain "QUM-v3 stanza aad" ++ ctx
def audienceKey (key c : Bytes) := derive key "QUM-v3 audience key" c
def audienceAad (c : Bytes) := domain "QUM-v3 audience aad" ++ c

def makeHeader (metadata : Metadata) (key : Bytes) (rs : List Recipient) : Option Header := do
  guard (key.length == 32 && metadata.id.length == 32 && metadata.sender.length == 64 &&
    (sigWidth metadata.sigId).isSome && (metadata.sigId != 0 || metadata.sender == List.replicate 64 0))
  guard (!rs.isEmpty && rs.length ≤ 32 && (rs.map (·.fp)).Nodup)
  guard (rs.all fun r => r.fp.length == 64 && r.shared.length == 32 && kemWidth r.alg == some r.enc.length)
  let skeleton : Header := ⟨metadata, commitment metadata.id key,
    rs.map (fun r => ⟨r.alg,r.enc,List.replicate 48 0⟩), List.replicate (64*rs.length+16) 0, []⟩
  let c := skeleton.core
  let stanzas := rs.zipIdx.map fun (r,i) =>
    let ctx := context c i r.alg r.fp
    Stanza.mk r.alg r.enc (RFC8439.sealAEAD (wrapKey r.shared ctx) z12 (wrapAad ctx) key)
  let audience := RFC8439.sealAEAD (audienceKey key c) z12 (audienceAad c) (rs.flatMap (·.fp))
  let h := { skeleton with stanzas, audience }
  return {h with mac := headerMac key h.body}

private def be (bs : Bytes) := bs.foldl (fun a b => 256*a+b) 0
private def readStanzas : Nat → Bytes → Option (List Stanza × Bytes)
  | 0, rest => some ([],rest)
  | n+1, a::b::c::d::rest => do
    let alg ← KeyAlgorithm.decode a b
    let width ← kemWidth alg
    guard ([c,d] == u16 width && width+48 ≤ rest.length)
    let (more,left) ← readStanzas n (rest.drop (width+48))
    return (⟨alg,rest.take width,(rest.drop width).take 48⟩ :: more,left)
  | _, _ => none

/-- Parse exactly one header and retain the received framing for authentication. -/
private def parseFields (raw : Bytes) : Option Header := do
  guard (174 ≤ raw.length && raw.length ≤ 65536 && raw.take 6 == magic ++ u16 suite)
  guard ((raw.drop 6).take 4 == u32 raw.length)
  let n := be ((raw.drop 10).take 2)
  let sid := be ((raw.drop 12).take 2)
  let sender := (raw.drop 46).take 64
  guard (0 < n && n ≤ 32 && (sigWidth sid).isSome && (sid != 0 || sender == List.replicate 64 0))
  let (stanzas,tail) ← readStanzas n (raw.drop 174)
  guard (tail.length == 64*n+16+64)
  let h : Header := ⟨⟨(raw.drop 14).take 32,sid,sender⟩,(raw.drop 110).take 64,stanzas,
    tail.take (64*n+16),tail.drop (64*n+16)⟩
  return h

/-- The wire representation is unique for every successfully decoded header. -/
def parseHeader (raw : Bytes) : Option Header := do
  let h ← parseFields raw
  if h.encode == raw then some h else none

theorem parse_canonical (raw : Bytes) (h : Header) (ok : parseHeader raw = some h) :
    h.encode = raw := by
  unfold parseHeader at ok
  cases hr : parseFields raw with
  | none => simp [hr] at ok
  | some a =>
    simp [hr] at ok
    exact ok.2 ▸ ok.1

def pick : List (Nat × Bytes) → Option (Nat × Bytes)
  | [one] => some one
  | _ => none

theorem unique_selection (candidates : List (Nat × Bytes)) (i : Nat) (key : Bytes) :
    pick candidates = some (i,key) ↔ candidates = [(i,key)] := by
  cases candidates with
  | nil => simp [pick]
  | cons head tail => cases tail <;> simp [pick]

def validWraps (skAlg : KeyAlgorithm) (fp c : Bytes) (decap : Bytes → Option Bytes)
    (stanzas : List Stanza) : List (Nat × Bytes) :=
  stanzas.zipIdx.filterMap fun (s,i) => do
    guard (s.alg == skAlg)
    let ss ← decap s.enc
    let ctx := context c i skAlg fp
    let k ← RFC8439.openAEAD (wrapKey ss ctx) z12 (wrapAad ctx) s.wrap
    return (i,k)

def audienceEntries (n : Nat) (bytes : Bytes) :=
  (List.range n).map (fun i => (bytes.drop (64*i)).take 64)

/-- Specification of the aggregate result. Timing of the Rust scan is a separate property. -/
def authenticate (alg : KeyAlgorithm) (fp : Bytes) (decap : Bytes → Option Bytes) (h : Header) : Option Bytes := do
  let (i,key) ← pick (validWraps alg fp h.core decap h.stanzas)
  guard (h.mac == headerMac key h.body && h.commitment == commitment h.metadata.id key)
  let audience ← RFC8439.openAEAD (audienceKey key h.core) z12 (audienceAad h.core) h.audience
  let entries := audienceEntries h.stanzas.length audience
  guard (entries.Nodup && entries[i]? == some fp)
  return key

theorem honest_recipient (alg : KeyAlgorithm) (fp key : Bytes) (decap : Bytes → Option Bytes)
    (h : Header) (i : Nat) (entries : Bytes)
    (hw : validWraps alg fp h.core decap h.stanzas = [(i,key)])
    (hm : h.mac = headerMac key h.body) (hc : h.commitment = commitment h.metadata.id key)
    (ha : RFC8439.openAEAD (audienceKey key h.core) z12 (audienceAad h.core) h.audience = some entries)
    (hu : (audienceEntries h.stanzas.length entries).Nodup)
    (hi : (audienceEntries h.stanzas.length entries)[i]? = some fp) :
    authenticate alg fp decap h = some key := by
  simp [authenticate, hw, pick, hm, hc, ha, hu, hi]

theorem header_coverage (h : Header) : headerHash h.encode =
    Fips202.sha3_512 (domain "QUM-v3 header hash" ++ (h.preamble ++ h.stanzas.flatMap Stanza.encode ++
      h.audience ++ h.mac)) := rfl

end QumV3

namespace QumV3

/-- Structural and registry constraints for a suite-1 wire header. -/
structure Header.WellFormed (h : Header) : Prop where
  idLen : h.metadata.id.length = 32
  senderLen : h.metadata.sender.length = 64
  commitmentLen : h.commitment.length = 64
  macLen : h.mac.length = 64
  countPos : 0 < h.stanzas.length
  countMax : h.stanzas.length ≤ 32
  sigKnown : (sigWidth h.metadata.sigId).isSome = true
  unsignedSender : h.metadata.sigId = 0 → h.metadata.sender = List.replicate 64 0
  stanzas : ∀ s ∈ h.stanzas, kemWidth s.alg = some s.enc.length ∧ s.wrap.length = 48
  audienceLen : h.audience.length = 64*h.stanzas.length + 16
  bounded : h.len ≤ 65536

private theorem read_encoded_stanzas (ss : List Stanza) (tail : Bytes)
    (valid : ∀ s ∈ ss, kemWidth s.alg = some s.enc.length ∧ s.wrap.length = 48) :
    readStanzas ss.length (ss.flatMap Stanza.encode ++ tail) = some (ss,tail) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨alg,enc,wrap⟩ := s
    obtain ⟨hkem,hwrap⟩ := valid ⟨alg,enc,wrap⟩ (by simp)
    change kemWidth alg = some enc.length at hkem
    change wrap.length = 48 at hwrap
    have hrest := ih (fun s hs => valid s (by simp [hs]))
    let rem := ss.flatMap Stanza.encode ++ tail
    have ht : (enc ++ wrap ++ rem).take enc.length = enc := by simp [List.append_assoc]
    have hw : ((enc ++ wrap ++ rem).drop enc.length).take 48 = wrap := by rw [List.append_assoc,List.drop_left,←hwrap,List.take_left]
    have hd : (enc ++ wrap ++ rem).drop (enc.length+48) = rem := by rw [←hwrap,←List.length_append,List.drop_left]
    have bound : enc.length+48 ≤ (enc ++ wrap ++ rem).length := by simp [hwrap]
    have encoded (a b : Nat) (halg : KeyAlgorithm.decode a b = some alg)
        (hab : u16 alg.id = [a,b]) :
        readStanzas (ss.length+1) ((⟨alg,enc,wrap⟩ : Stanza).encode ++ rem) =
          some (⟨alg,enc,wrap⟩ :: ss,tail) := by
      unfold Stanza.encode descriptor
      rw [hab]
      simp only [List.append_assoc]
      change readStanzas (ss.length+1) (a :: b :: (enc.length / 256 % 256) :: (enc.length % 256) ::
        (enc ++ (wrap ++ rem))) = _
      rw [←List.append_assoc enc wrap rem,readStanzas]
      simp only [halg,Option.bind_eq_bind,Option.bind,hkem,
        show [enc.length / 256 % 256,enc.length % 256] = u16 enc.length by rfl,
        beq_self_eq_true,bound,decide_true,Bool.and_self,guard,ite_true,pure,ht,hw,hd]
      rw [hrest]
    rw [List.length_cons,List.flatMap_cons,List.append_assoc]
    change readStanzas (ss.length + 1) ((⟨alg,enc,wrap⟩ : Stanza).encode ++ rem) = _
    cases alg
    · exact encoded 0 1 rfl rfl
    · exact encoded 0 2 rfl rfl
    all_goals simp [kemWidth] at hkem

private theorem be_u16 (n : Nat) (h : n < 65536) : be (u16 n) = n := by
  simp [be,u16]; omega

private theorem field_at (l field r : Bytes) :
    ((l++field++r).drop l.length).take field.length = field := by simp [List.append_assoc]

/-- Encoding and parsing are mutual inverses on every well-formed header. -/
theorem parse_encoded_header (h : Header) (v : h.WellFormed) : parseHeader h.encode = some h := by
  let p6 := magic ++ u16 suite
  let p10 := p6 ++ u32 h.len
  let p12 := p10 ++ u16 h.stanzas.length
  let p14 := p12 ++ u16 h.metadata.sigId
  let p46 := p14 ++ h.metadata.id
  let p110 := p46 ++ h.metadata.sender
  let tail := h.audience ++ h.mac
  let rest := h.stanzas.flatMap Stanza.encode ++ tail
  have l46 : p46.length = 46 := by simp [p46,p14,p12,p10,p6,magic,u16,u32,v.idLen]
  have l110 : p110.length = 110 := by simp [p110,l46,v.senderLen]
  have l174 : h.preamble.length = 174 := by
    change (p110 ++ h.commitment).length = 174
    simp [l110,v.commitmentLen]
  have raw : h.encode = h.preamble ++ rest := by simp [Header.encode,Header.body,rest,tail,List.append_assoc]
  have actual : h.encode.length = h.len := by simp [Header.encode,Header.body,l174,v.macLen,Header.len,Nat.add_assoc]
  have bound := v.bounded
  have lower : 174 ≤ h.len := by unfold Header.len; omega
  have hl (l x r : Bytes) (eqn : l++x++r = h.encode) : (h.encode.drop l.length).take x.length = x := eqn ▸ field_at l x r
  have preMagic : h.encode.take 6 = p6 := by
    have r := hl [] p6 (u32 h.len ++ u16 h.stanzas.length ++ u16 h.metadata.sigId ++ h.metadata.id ++
      h.metadata.sender ++ h.commitment ++ rest) (by simp [raw, Header.preamble,p6,List.append_assoc])
    simpa only [List.length_nil,List.drop_zero,show p6.length = 6 by rfl] using r
  have lenField := hl p6 (u32 h.len) (u16 h.stanzas.length ++ u16 h.metadata.sigId ++ h.metadata.id ++
    h.metadata.sender ++ h.commitment ++ rest) (by simp [raw,Header.preamble,p6,List.append_assoc])
  change (h.encode.drop 6).take 4 = u32 h.len at lenField
  have countField := hl p10 (u16 h.stanzas.length) (u16 h.metadata.sigId ++ h.metadata.id ++ h.metadata.sender ++ h.commitment ++ rest)
    (by simp [raw,Header.preamble,p10,p6,List.append_assoc])
  change (h.encode.drop 10).take 2 = u16 h.stanzas.length at countField
  have sigField := hl p12 (u16 h.metadata.sigId) (h.metadata.id ++ h.metadata.sender ++ h.commitment ++ rest)
    (by simp [raw,Header.preamble,p12,p10,p6,List.append_assoc])
  change (h.encode.drop 12).take 2 = u16 h.metadata.sigId at sigField
  have idField := hl p14 h.metadata.id (h.metadata.sender ++ h.commitment ++ rest)
    (by simp [raw,Header.preamble,p14,p12,p10,p6,List.append_assoc])
  rw [v.idLen] at idField
  change (h.encode.drop 14).take 32 = h.metadata.id at idField
  have senderField := hl p46 h.metadata.sender (h.commitment ++ rest)
    (by simp [raw,Header.preamble,p46,p14,p12,p10,p6,List.append_assoc])
  rw [l46,v.senderLen] at senderField
  have comField := hl p110 h.commitment rest (by rw [raw]; rfl)
  rw [l110,v.commitmentLen] at comField
  have afterPreamble : h.encode.drop 174 = rest := by rw [raw,←l174,List.drop_left]
  have readS := read_encoded_stanzas h.stanzas tail v.stanzas
  have known := v.sigKnown
  have sigSmall : h.metadata.sigId < 65536 := by
    unfold sigWidth at known
    split at known <;> simp_all
  have zeroSender : (h.metadata.sigId != 0 || h.metadata.sender == List.replicate 64 0) = true := by
    by_cases hz : h.metadata.sigId = 0 <;> simp [hz,v.unsignedSender]
  have aud : tail.take (64*h.stanzas.length+16) = h.audience := by rw [←v.audienceLen]; exact List.take_left
  have mac : tail.drop (64*h.stanzas.length+16) = h.mac := by rw [←v.audienceLen]; exact List.drop_left
  have tailLen : tail.length = 64*h.stanzas.length+16+64 := by simp [tail,v.audienceLen,v.macLen]
  have fields : parseFields h.encode = some h := by
    simp only [parseFields,actual,lower,bound,preMagic,lenField, countField,sigField,senderField,idField,comField,afterPreamble,
      be_u16 _ (show h.stanzas.length < 65536 by have := v.countMax; omega),be_u16 _ sigSmall,
      v.countPos,v.countMax,v.sigKnown,zeroSender,decide_true,beq_self_eq_true,Bool.and_self,p6,rest,readS,
      tailLen,aud,mac,guard,ite_true,pure,Option.bind_eq_bind,Option.bind]
  simp [parseHeader,fields]

end QumV3
