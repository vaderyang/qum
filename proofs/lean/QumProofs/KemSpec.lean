/-
  FIPS 203 Algorithms 13–18 (K-PKE and the internal ML-KEM algorithms) for
  ML-KEM-768 and ML-KEM-1024 (η1 = η2 = 2), and the input checks of §7.

  The symmetric primitives are parameters (`Prims`): the specification is FIPS
  203 for whatever H, G, J, PRF and SampleNTT are, exactly as the standard
  defines ML-KEM in terms of them (§4.1). Byte strings are lists of byte values;
  polynomials are `Spec.Poly` (lists over Z_q); vectors and matrices are lists.
-/
import QumProofs.Spec

namespace Spec

/-- The functions FIPS 203 §4.1 defines ML-KEM in terms of. -/
structure Prims where
  /-- H(s) = SHA3-256(s), 32 bytes. -/
  H : List Nat → List Nat
  /-- G(c) = SHA3-512(c), split into two 32-byte halves. -/
  G : List Nat → List Nat × List Nat
  /-- J(s) = SHAKE256(s, 8·32), 32 bytes. -/
  J : List Nat → List Nat
  /-- PRF_2(s, b) = SHAKE256(s ‖ b, 8·128), 128 bytes. -/
  PRF : List Nat → Nat → List Nat
  /-- SampleNTT(B) (Algorithm 7, including its XOF), for B = ρ ‖ j ‖ i. -/
  SampleNTT : List Nat → Poly

/-- The supported FIPS 203 Table 2 parameter sets, both with η₁ = η₂ = 2. -/
inductive ParameterSet where
  | mlkem768
  | mlkem1024

namespace ParameterSet

def k : ParameterSet → Nat
  | .mlkem768 => 3
  | .mlkem1024 => 4

def du : ParameterSet → Nat
  | .mlkem768 => 10
  | .mlkem1024 => 11

def dv : ParameterSet → Nat
  | .mlkem768 => 4
  | .mlkem1024 => 5

def dkPkeLen (p : ParameterSet) : Nat := 384 * p.k
def ekLen (p : ParameterSet) : Nat := p.dkPkeLen + 32
def dkLen (p : ParameterSet) : Nat := p.dkPkeLen + p.ekLen + 64
def uBytes (p : ParameterSet) : Nat := 32 * p.du
def vBytes (p : ParameterSet) : Nat := 32 * p.dv
def c1Len (p : ParameterSet) : Nat := p.uBytes * p.k
def ctLen (p : ParameterSet) : Nat := p.c1Len + p.vBytes

end ParameterSet

abbrev k : Nat := ParameterSet.mlkem768.k
abbrev du : Nat := ParameterSet.mlkem768.du
abbrev dv : Nat := ParameterSet.mlkem768.dv

/-- The zero polynomial. -/
def zeroPoly : Poly := List.replicate 256 0

/-- Σ_i a[i] ∘ b[i] in the NTT domain (the products of Algorithm 13 line 18 and
    Algorithm 14 lines 19 and 21). -/
def dotNTT (a b : List Poly) : Poly :=
  (List.zipWith multiplyNTTs a b).foldl polyAdd zeroPoly

/-- Coefficients as integers in [0, q). -/
def vals (f : Poly) : List Nat := f.map (·.val)

/-- ByteEncode_d applied to a vector: the concatenation of the encodings. -/
def encodeVec (d : Nat) (v : List Poly) (f : Poly → List Nat) : List Nat :=
  (v.map f).flatten

/-- Bytes [a, a + n) of B. -/
def chunk (B : List Nat) (a n : Nat) : List Nat := (B.drop a).take n

/-- Â[i][j] = SampleNTT(ρ ‖ j ‖ i) (Algorithm 13, lines 3–7; Algorithm 14, lines 4–8). -/
def genMatrixFor (p : ParameterSet) (P : Prims) (ρ : List Nat) : List (List Poly) :=
  (List.range p.k).map fun i => (List.range p.k).map fun j => P.SampleNTT (ρ ++ [j, i])

/-- SamplePolyCBD_2(PRF_2(s, N)). -/
def cbdPRF (P : Prims) (s : List Nat) (N : Nat) : Poly := samplePolyCBD 2 (P.PRF s N)

/-- K-PKE.KeyGen(d) (Algorithm 13). Returns (ek_PKE, dk_PKE). -/
def kpkeKeyGenFor (p : ParameterSet) (P : Prims) (d : List Nat) : List Nat × List Nat :=
  let (ρ, σ) := P.G (d ++ [p.k])
  let A := genMatrixFor p P ρ
  let s := (List.range p.k).map fun i => ntt (cbdPRF P σ i)
  let e := (List.range p.k).map fun i => ntt (cbdPRF P σ (p.k + i))
  let t := (List.range p.k).map fun i => polyAdd (dotNTT A[i]! s) e[i]!
  (encodeVec 12 t (fun f => byteEncode 12 (vals f)) ++ ρ,
   encodeVec 12 s (fun f => byteEncode 12 (vals f)))

/-- K-PKE.Encrypt(ek_PKE, m, r) (Algorithm 14). -/
def kpkeEncryptFor (p : ParameterSet) (P : Prims) (ek m r : List Nat) : List Nat :=
  let t := (List.range p.k).map fun i => (byteDecode 12 (chunk ek (384 * i) 384)).map (fun (x : Nat) => (x : Zq))
  let ρ := chunk ek p.dkPkeLen 32
  let A := genMatrixFor p P ρ
  let y := (List.range p.k).map fun i => ntt (cbdPRF P r i)
  let e1 := (List.range p.k).map fun i => cbdPRF P r (p.k + i)
  let e2 := cbdPRF P r (2 * p.k)
  let u := (List.range p.k).map fun i => polyAdd (nttInv (dotNTT (A.map (·[i]!)) y)) e1[i]!
  let μ := (byteDecode 1 m).map (fun b => (decompress 1 b : Zq))
  let v := polyAdd (polyAdd (nttInv (dotNTT t y)) e2) μ
  encodeVec p.du u (fun f => byteEncode p.du (f.map (fun x => compress p.du x.val))) ++
    byteEncode p.dv (v.map (fun x => compress p.dv x.val))

/-- K-PKE.Decrypt(dk_PKE, c) (Algorithm 15). -/
def kpkeDecryptFor (p : ParameterSet) (dk c : List Nat) : List Nat :=
  let u := (List.range p.k).map fun i =>
    (byteDecode p.du (chunk c (p.uBytes * i) p.uBytes)).map (fun b => (decompress p.du b : Zq))
  let v := (byteDecode p.dv (chunk c p.c1Len p.vBytes)).map (fun b => (decompress p.dv b : Zq))
  let s := (List.range p.k).map fun i => (byteDecode 12 (chunk dk (384 * i) 384)).map (fun (x : Nat) => (x : Zq))
  let w := polySub v (nttInv (dotNTT s (u.map ntt)))
  byteEncode 1 (w.map (fun x => compress 1 x.val))

/-- ML-KEM.KeyGen_internal(d, z) (Algorithm 16). Returns (ek, dk). -/
def keyGenInternalFor (p : ParameterSet) (P : Prims) (d z : List Nat) : List Nat × List Nat :=
  let (ek, dkPKE) := kpkeKeyGenFor p P d
  (ek, dkPKE ++ ek ++ P.H ek ++ z)

/-- Encapsulation key check (§7.2): ByteEncode12(ByteDecode12(ek[0 : 384k])) = ek[0 : 384k]. -/
def ekValidFor (p : ParameterSet) (ek : List Nat) : Prop :=
  ∀ i < p.k, byteEncode 12 (byteDecode 12 (chunk ek (384 * i) 384)) = chunk ek (384 * i) 384

/-- Keep the bounded decision out of unrelated kernel reductions on symbolic keys. -/
@[instance] opaque decideEkValidFor (p : ParameterSet) (ek : List Nat) : Decidable (ekValidFor p ek) := by
  unfold ekValidFor
  infer_instance

/-- ML-KEM.Encaps_internal(ek, m) (Algorithm 17) after the check of §7.2:
    `none` if the check fails, otherwise (K, c). -/
def encapsInternalFor (p : ParameterSet) (P : Prims) (ek m : List Nat) :
    Option (List Nat × List Nat) :=
  if ekValidFor p ek then
    let (K, r) := P.G (m ++ P.H ek)
    some (K, kpkeEncryptFor p P ek m r)
  else none

/-- ML-KEM.Decaps_internal(dk, c) (Algorithm 18) after the hash check of §7.3:
    `none` if H(ek) stored in dk is wrong, otherwise K. -/
def decapsInternalFor (p : ParameterSet) (P : Prims) (dk c : List Nat) : Option (List Nat) :=
  let dkPKE := chunk dk 0 p.dkPkeLen
  let ek := chunk dk p.dkPkeLen p.ekLen
  let h := chunk dk (p.dkPkeLen + p.ekLen) 32
  let z := chunk dk (p.dkLen - 32) 32
  if P.H ek ≠ h then none else
    let m' := kpkeDecryptFor p dkPKE c
    let (K', r') := P.G (m' ++ h)
    let Kbar := P.J (z ++ c)
    let c' := kpkeEncryptFor p P ek m' r'
    some (if c ≠ c' then Kbar else K')

/-! The original ML-KEM-768 specification names used by X-Wing and the
    existing refinement theorems. -/

abbrev genMatrix := genMatrixFor .mlkem768
abbrev kpkeKeyGen := kpkeKeyGenFor .mlkem768
abbrev kpkeEncrypt := kpkeEncryptFor .mlkem768
abbrev kpkeDecrypt := kpkeDecryptFor .mlkem768
abbrev keyGenInternal := keyGenInternalFor .mlkem768
abbrev ekValid := ekValidFor .mlkem768
abbrev decideEkValid := decideEkValidFor .mlkem768
abbrev encapsInternal := encapsInternalFor .mlkem768
abbrev decapsInternal := decapsInternalFor .mlkem768

end Spec
