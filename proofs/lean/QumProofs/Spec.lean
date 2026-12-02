/-
  FIPS 203 specification of the number-theoretic transform, over ZMod 3329.

  This file depends only on Mathlib, not on the extracted Rust code: it is the
  reference that `QumProofs.Ntt` proves the Rust implementation against.
  Each definition is a line-by-line transcription of FIPS 203 Algorithm 9,
  with the `for` loops written as folds.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Spec

abbrev q : Nat := 3329
abbrev Zq := ZMod q

/-- A polynomial in R_q = Z_q[X]/(X^256 + 1), given by its 256 coefficients
    (a list of length 256). -/
abbrev Poly := List Zq

/-- BitRev7 (FIPS 203 §2.3): reverse the 7 least significant bits. -/
def bitRev7 (i : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc + (i / 2 ^ b % 2) * 2 ^ (6 - b)) 0

/-- ζ = 17, a primitive 256-th root of unity modulo q (FIPS 203 §4.3). -/
def ζ : Zq := 17

/-- `zeta ← ζ^BitRev7(i) mod q` (Algorithm 9, line 5). -/
def zeta (i : Nat) : Zq := ζ ^ bitRev7 i

/-- Algorithm 9, lines 8–10, for one index `j`:
    `t ← zeta · f[j+len]; f[j+len] ← f[j] − t; f[j] ← f[j] + t`. -/
def ctStep (z : Zq) (len : Nat) (f : Poly) (j : Nat) : Poly :=
  let t := z * f[j + len]!
  (f.set (j + len) (f[j]! - t)).set j (f[j]! + t)

/-- Algorithm 9, lines 7–11: `for (j ← start; j < start + len; j++)`. -/
def ctBlock (z : Zq) (len start : Nat) (f : Poly) : Poly :=
  (List.range' start len).foldl (ctStep z len) f

/-- Algorithm 9, lines 5–11 for the block number `k` (`start = 2·len·k`):
    pick `zeta ← ζ^BitRev7(i)`, increment `i`, run the block. -/
def nttBlock (len : Nat) (fi : Poly × Nat) (k : Nat) : Poly × Nat :=
  (ctBlock (zeta fi.2) len (2 * len * k) fi.1, fi.2 + 1)

/-- Algorithm 9, lines 4–12 for one value of `len`:
    `for (start ← 0; start < 256; start ← start + 2·len)`. -/
def nttLayer (len : Nat) (fi : Poly × Nat) : Poly × Nat :=
  (List.range (128 / len)).foldl (nttBlock len) fi

/-- The values of `len` taken by Algorithm 9, line 3:
    `for (len ← 128; len ≥ 2; len ← len/2)`. -/
def nttLens : List Nat := [128, 64, 32, 16, 8, 4, 2]

/-- Algorithm 9: NTT(f), starting with `i ← 1` (line 2). -/
def ntt (f : Poly) : Poly :=
  (nttLens.foldl (fun fi len => nttLayer len fi) (f, 1)).1

/-! ## Algorithm 10: NTT⁻¹ -/

/-- Algorithm 10, lines 8–10, for one index `j`:
    `t ← f[j]; f[j] ← t + f[j+len]; f[j+len] ← zeta · (f[j+len] − t)`. -/
def gsStep (z : Zq) (len : Nat) (f : Poly) (j : Nat) : Poly :=
  let t := f[j]!
  (f.set j (t + f[j + len]!)).set (j + len) (z * (f[j + len]! - t))

/-- Algorithm 10, lines 7–11: `for (j ← start; j < start + len; j++)`. -/
def gsBlock (z : Zq) (len start : Nat) (f : Poly) : Poly :=
  (List.range' start len).foldl (gsStep z len) f

/-- Algorithm 10, lines 5–11 for block number `k` (`start = 2·len·k`):
    pick `zeta ← ζ^BitRev7(i)`, decrement `i`, run the block. -/
def invBlock (len : Nat) (fi : Poly × Nat) (k : Nat) : Poly × Nat :=
  (gsBlock (zeta fi.2) len (2 * len * k) fi.1, fi.2 - 1)

/-- Algorithm 10, lines 4–12 for one value of `len`. -/
def invLayer (len : Nat) (fi : Poly × Nat) : Poly × Nat :=
  (List.range (128 / len)).foldl (invBlock len) fi

/-- The values of `len` taken by Algorithm 10, line 3:
    `for (len ← 2; len ≤ 128; len ← 2·len)`. -/
def invLens : List Nat := [2, 4, 8, 16, 32, 64, 128]

/-- Algorithm 10: NTT⁻¹(f), starting with `i ← 127` (line 2) and ending with
    `f ← f · 3303 mod q` (line 14; 3303 = 128⁻¹ mod q). -/
def nttInv (f : Poly) : Poly :=
  (invLens.foldl (fun fi len => invLayer len fi) (f, 127)).1.map (· * 3303)

/-! ## Algorithms 11 and 12: multiplication in the NTT domain -/

/-- Algorithm 12: BaseCaseMultiply(a0, a1, b0, b1, γ), the product of
    a0 + a1·X and b0 + b1·X modulo X² − γ. -/
def baseCaseMultiply (a0 a1 b0 b1 γ : Zq) : Zq × Zq :=
  (a0 * b0 + a1 * b1 * γ, a0 * b1 + a1 * b0)

/-- `ζ^(2·BitRev7(i)+1)` (Algorithm 11, line 2). -/
def gamma (i : Nat) : Zq := ζ ^ (2 * bitRev7 i + 1)

/-- Algorithm 11, line 2, for one index `i`:
    `(ĥ[2i], ĥ[2i+1]) ← BaseCaseMultiply(f̂[2i], f̂[2i+1], ĝ[2i], ĝ[2i+1], ζ^(2·BitRev7(i)+1))`. -/
def multiplyStep (f g h : Poly) (i : Nat) : Poly :=
  let c := baseCaseMultiply f[2 * i]! f[2 * i + 1]! g[2 * i]! g[2 * i + 1]! (gamma i)
  (h.set (2 * i) c.1).set (2 * i + 1) c.2

/-- Algorithm 11: MultiplyNTTs(f̂, ĝ), `for (i ← 0; i < 128; i++)`. Every entry
    of ĥ is written, so its initial value (here 0) does not matter. -/
def multiplyNTTs (f g : Poly) : Poly :=
  (List.range 128).foldl (multiplyStep f g) (List.replicate 256 0)

/-! ## Addition and subtraction in R_q -/

/-- Addition in R_q: coefficient-wise (FIPS 203 §2.4.4). -/
def polyAdd (f g : Poly) : Poly := List.zipWith (· + ·) f g

/-- Subtraction in R_q: coefficient-wise (FIPS 203 §2.4.4). -/
def polySub (f g : Poly) : Poly := List.zipWith (· - ·) f g

/-! ## Compression (FIPS 203 §4.2.1, (4.7) and (4.8)) -/

/-- Compress_d(x) = ⌈(2^d / q) · x⌋ mod 2^d for x ∈ [0, q), where ⌈·⌋ rounds
    half up: ⌈a / b⌋ = ⌊(2a + b) / (2b)⌋. -/
def compress (d x : Nat) : Nat := (2 ^ (d + 1) * x + q) / (2 * q) % 2 ^ d

/-- Decompress_d(y) = ⌈(q / 2^d) · y⌋ for y ∈ [0, 2^d). -/
def decompress (d y : Nat) : Nat := (2 * q * y + 2 ^ d) / 2 ^ (d + 1)

/-! ## Byte encoding (FIPS 203 Algorithms 3–6) -/

/-- BitsToBytes (Algorithm 3): byte i collects bits 8i … 8i+7, least significant first. -/
def bitsToBytes (b : List Nat) : List Nat :=
  (List.range (b.length / 8)).map (fun i => ∑ j ∈ Finset.range 8, b[8 * i + j]! * 2 ^ j)

/-- BytesToBits (Algorithm 4): bit 8i + j is bit j of byte i. -/
def bytesToBits (B : List Nat) : List Nat :=
  (List.range (8 * B.length)).map (fun k => B[k / 8]! / 2 ^ (k % 8) % 2)

/-- ByteEncode_d (Algorithm 5): bit j of F[i] (F[i] ∈ [0, m)) goes to bit
    position i·d + j, then the bits are packed with BitsToBytes. -/
def byteEncode (d : Nat) (F : List Nat) : List Nat :=
  bitsToBytes ((List.range (256 * d)).map (fun k => F[k / d]! / 2 ^ (k % d) % 2))

/-- ByteDecode_d (Algorithm 6): F[i] = Σ_j b[i·d + j]·2^j mod m, where
    b = BytesToBits(B) and m = 2^d for d < 12, m = q for d = 12. -/
def byteDecode (d : Nat) (B : List Nat) : List Nat :=
  let bits := bytesToBits B
  (List.range 256).map (fun i =>
    (∑ j ∈ Finset.range d, bits[i * d + j]! * 2 ^ j) % (if d = 12 then q else 2 ^ d))

/-! ## Sampling (FIPS 203 §4.2.2) -/

/-- Algorithm 7 (SampleNTT), lines 5–13, on one 3-byte group C of the XOF output,
    given the coefficients â accepted so far: d1 and d2 are accepted if below q,
    until 256 coefficients have been accepted (the `while j < 256` condition). -/
def sampleStep (a : List Nat) (C : Nat × Nat × Nat) : List Nat :=
  if a.length < 256 then
    let d1 := C.1 + 256 * (C.2.1 % 16)
    let d2 := C.2.1 / 16 + 16 * C.2.2
    let a := if d1 < q then a ++ [d1] else a
    if d2 < q ∧ a.length < 256 then a ++ [d2] else a
  else a

/-- The consecutive 3-byte groups (Squeeze(ctx, 3)) of an XOF output prefix. -/
def triples (B : List Nat) : List (Nat × Nat × Nat) :=
  (List.range (B.length / 3)).map (fun k => (B[3 * k]!, B[3 * k + 1]!, B[3 * k + 2]!))

/-- Algorithm 7 run on the XOF output bytes B: the coefficients accepted from them
    (all 256 coefficients of â once B is long enough). -/
def sampleNTT (B : List Nat) : List Nat := (triples B).foldl sampleStep []

/-- Algorithm 8: SamplePolyCBD_η(B) for B of 64·η bytes, with b = BytesToBits(B):
    f[i] = (Σ_{j<η} b[2iη + j]) − (Σ_{j<η} b[2iη + η + j]) mod q. -/
def samplePolyCBD (eta : Nat) (B : List Nat) : Poly :=
  let bits := bytesToBits B
  (List.range 256).map (fun i =>
    ((∑ j ∈ Finset.range eta, bits[2 * i * eta + j]! : Nat) : Zq) -
    ((∑ j ∈ Finset.range eta, bits[2 * i * eta + eta + j]! : Nat) : Zq))

end Spec
