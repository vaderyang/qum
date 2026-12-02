import QumProofs.Fips202
import QumProofs.Fips204Math

/-! Executable byte-oriented transcription of FIPS 204 algorithms 6–8 and
    22–34, with the optional Appendix C rejection limits. -/

namespace Fips204

def rejNTTBytes : Nat := 894
def rejBoundedBytes : Nat := 481
def sampleInBallBytes : Nat := 221
def signAttempts : Nat := 821

def coeffFromThreeBytes (x y z : Nat) : Option Nat :=
  let r := x + 256 * y + 65536 * (z % 128)
  if r < q then some r else none

def coeffFromHalfByte (eta x : Nat) : Option Nat :=
  if eta = 2 ∧ x < 15 then some (modQ (2 - ((x % 5 : Nat) : Int)))
  else if eta = 4 ∧ x < 9 then some (modQ (4 - (x : Int)))
  else none

def triples : Bytes → List (Nat × Nat × Nat)
  | x :: y :: z :: tail => (x, y, z) :: triples tail
  | _ => []

def takePoly (xs : List Nat) : Option Poly :=
  let a := (xs.take n).toArray
  if a.size = n then some a else none

def rejNTTPoly (seed : Bytes) : Option Poly :=
  takePoly ((triples (Fips202.shake128 seed rejNTTBytes)).filterMap
    (fun (x,y,z) => coeffFromThreeBytes x y z))

def rejBoundedPoly (eta : Nat) (seed : Bytes) : Option Poly :=
  let half := (Fips202.shake256 seed rejBoundedBytes).flatMap (fun b => [b % 16, b / 16])
  takePoly (half.filterMap (coeffFromHalfByte eta))

def expandA (p : Params) (rho : Bytes) : Option Matrix := do
  let rows ← (List.range p.k).mapM fun row => do
    let cols ← (List.range p.l).mapM fun col => rejNTTPoly (rho ++ [col,row])
    return cols.toArray
  return rows.toArray

def expandS (p : Params) (rho : Bytes) : Option (Vector × Vector) := do
  let s1 ← (List.range p.l).mapM (fun i => rejBoundedPoly p.eta (rho ++ intToBytes 2 i))
  let s2 ← (List.range' p.l p.k).mapM (fun i => rejBoundedPoly p.eta (rho ++ intToBytes 2 i))
  return (s1.toArray, s2.toArray)

def expandMask (p : Params) (rho : Bytes) (nonce : Nat) : Vector :=
  (List.range' nonce p.l).toArray.map fun i =>
    bitUnpack p.zWidth p.gamma1 (Fips202.shake256 (rho ++ intToBytes 2 i) (32 * p.zWidth))

def nextBallIndex (i : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | j :: rest => if j ≤ i then some (j, rest) else nextBallIndex i rest

/-- Algorithm 29 reads its signs low bit first from the first eight bytes. -/
def ballSign (bytes : Bytes) (t : Nat) : Nat :=
  if (bytes[t/8]! >>> (t%8)) % 2 = 0 then 1 else q-1

def sampleBallLoop (tau : Nat) (bytes : Bytes) : Nat → Nat → Bytes → Poly → Option Poly
  | 0, _, _, c => some c
  | fuel+1, t, stream, c => do
    let i := n - tau + t
    let (j, rest) ← nextBallIndex i stream
    let next := (c.set! i c[j]!).set! j (ballSign bytes t)
    sampleBallLoop tau bytes fuel (t+1) rest next

def sampleInBall (p : Params) (seed : Bytes) : Option Poly :=
  let bytes := Fips202.shake256 seed sampleInBallBytes
  sampleBallLoop p.tau bytes p.tau 0 (bytes.drop 8) zeroPoly

def pkEncode (rho : Bytes) (t1 : Vector) : Bytes :=
  rho ++ t1.toList.flatMap (simpleBitPack 10)

def pkDecode (p : Params) (pk : Bytes) : Bytes × Vector :=
  (pk.take 32, (List.range p.k).toArray.map fun i =>
    simpleBitUnpack 10 (block pk (32 + 320*i) 320))

def skEncode (p : Params) (rho key tr : Bytes) (s1 s2 t0 : Vector) : Bytes :=
  rho ++ key ++ tr ++ s1.toList.flatMap (bitPack p.etaWidth p.eta) ++
    s2.toList.flatMap (bitPack p.etaWidth p.eta) ++ t0.toList.flatMap (bitPack 13 4096)

structure DecodedKey where
  rho : Bytes
  key : Bytes
  tr : Bytes
  s1 : Vector
  s2 : Vector
  t0 : Vector

def skDecode (p : Params) (sk : Bytes) : DecodedKey :=
  let width := 32 * p.etaWidth
  let small := fun i => bitUnpack p.etaWidth p.eta (block sk (128 + width*i) width)
  let s1 := (List.range p.l).toArray.map small
  let s2 := (List.range' p.l p.k).toArray.map small
  let t0 := (List.range p.k).toArray.map fun i =>
    bitUnpack 13 4096 (block sk (128 + width*(p.l+p.k) + 416*i) 416)
  ⟨sk.take 32, block sk 32 32, block sk 64 64, s1, s2, t0⟩

def sigEncode (p : Params) (commitment : Bytes) (z h : Vector) : Bytes :=
  commitment ++ z.toList.flatMap (bitPack p.zWidth p.gamma1) ++ hintBitPack p h

def sigDecode (p : Params) (sig : Bytes) : Option (Bytes × Vector × Vector) := do
  let width := 32 * p.zWidth
  let h ← hintBitUnpack p (sig.drop (p.cLen + width*p.l))
  let z := (List.range p.l).toArray.map fun i =>
    bitUnpack p.zWidth p.gamma1 (block sig (p.cLen + width*i) width)
  return (sig.take p.cLen, z, h)

def commitmentHash (p : Params) (mu : Bytes) (w1 : Vector) : Bytes :=
  Fips202.shake256 (mu ++ w1.toList.flatMap (simpleBitPack p.w1Width)) p.cLen

def keyGenInternal (set : ParameterSet) (xi : Bytes) : Option (Bytes × Bytes) := do
  if xi.length != 32 then return ← none
  let p := set.params
  let seeds := Fips202.shake256 (xi ++ [p.k, p.l]) 128
  let rho := seeds.take 32
  let a ← expandA p rho
  let (s1,s2) ← expandS p (block seeds 32 64)
  let tHat := matrixProduct a (s1.map ntt)
  let t := (List.range p.k).toArray.map fun i => map₂ add (nttInv tHat[i]!) s2[i]!
  let rounded := t.map (Array.map power2Round)
  let pk := pkEncode rho (rounded.map (Array.map Prod.fst))
  let tr := Fips202.shake256 pk 64
  return (pk, skEncode p rho (seeds.drop 96) tr s1 s2 (rounded.map (Array.map (modQ ∘ Prod.snd))))

structure SignState where
  a : Matrix
  mu : Bytes
  seed : Bytes
  s1Hat : Vector
  s2Hat : Vector
  t0Hat : Vector

inductive Attempt where
  | exhausted
  | retry
  | accepted (signature : Bytes)

/-- The iteration is allowed to stop on individual norm failures in the reference
    algorithm. The Rust algorithm computes all tests before deciding. -/
def signIteration (p : Params) (s : SignState) (nonce : Nat) : Attempt := Id.run do
  let y := expandMask p s.seed nonce
  let w := (matrixProduct s.a (y.map ntt)).map nttInv
  let w1 := w.map (Array.map (highBits p.gamma2))
  let commitment := commitmentHash p s.mu w1
  let some c := sampleInBall p commitment | return .exhausted
  let cHat := ntt c
  let cs1 := s.s1Hat.map (fun v => nttInv (product cHat v))
  let cs2 := s.s2Hat.map (fun v => nttInv (product cHat v))
  let z := (List.range p.l).toArray.map fun i => map₂ add y[i]! cs1[i]!
  let r := (List.range p.k).toArray.map fun i => map₂ sub w[i]! cs2[i]!
  let r0 := r.map (Array.map (modQ ∘ lowBits p.gamma2))
  if !within (p.gamma1-p.beta) z || !within (p.gamma2-p.beta) r0 then return .retry
  let ct0 := s.t0Hat.map (fun v => nttInv (product cHat v))
  if !within p.gamma2 ct0 then return .retry
  let h := (List.range p.k).toArray.map fun i =>
    map₂ (fun a b => makeHint p.gamma2 (sub 0 b) (add a b)) r[i]! ct0[i]!
  let weight := h.foldl (fun n row => row.foldl (· + ·) n) 0
  if weight > p.omega then return .retry
  return .accepted (sigEncode p commitment z h)

def signLoop (step : Nat → Attempt) (stride : Nat) : Nat → Nat → Option Bytes
  | 0, _ => none
  | fuel+1, nonce =>
    match step nonce with
    | .exhausted => none
    | .retry => signLoop step stride fuel (nonce + stride)
    | .accepted sig => some sig

def signInternal (set : ParameterSet) (sk messagePrime rnd : Bytes) : Option Bytes := do
  let p := set.params
  if sk.length != p.skLen || rnd.length != 32 then return ← none
  let parts := skDecode p sk
  let a ← expandA p parts.rho
  let mu := Fips202.shake256 (parts.tr ++ messagePrime) 64
  let seed := Fips202.shake256 (parts.key ++ rnd ++ mu) 64
  let s := ⟨a, mu, seed, parts.s1.map ntt, parts.s2.map ntt, parts.t0.map ntt⟩
  signLoop (signIteration p s) p.l signAttempts 0

def verifyInternal (set : ParameterSet) (pk messagePrime sig : Bytes) : Bool := Id.run do
  let p := set.params
  if pk.length != p.pkLen || sig.length != p.sigLen then return false
  let some (commitment,z,h) := sigDecode p sig | return false
  if !within (p.gamma1-p.beta) z then return false
  let (rho,t1) := pkDecode p pk
  let some a := expandA p rho | return false
  let some c := sampleInBall p commitment | return false
  let cHat := ntt c
  let tr := Fips202.shake256 pk 64
  let mu := Fips202.shake256 (tr ++ messagePrime) 64
  let az := matrixProduct a (z.map ntt)
  let ct := t1.map (fun w => product cHat (ntt (w.map (· * 2^13))))
  let w1 := (List.range p.k).toArray.map fun i =>
    map₂ (useHint p.gamma2) h[i]! (nttInv (map₂ sub az[i]! ct[i]!))
  return commitment == commitmentHash p mu w1

def pureMessage (context message : Bytes) : Bytes := [0, context.length] ++ context ++ message

def sign (p : ParameterSet) (sk message context rnd : Bytes) : Option Bytes :=
  if context.length > 255 then none else signInternal p sk (pureMessage context message) rnd

def verify (p : ParameterSet) (pk message context sig : Bytes) : Bool :=
  context.length <= 255 && verifyInternal p pk (pureMessage context message) sig

end Fips204
