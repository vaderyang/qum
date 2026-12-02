/-! The arithmetic and encodings of FIPS 204 §§7.2 and 7.4–7.6.
    Elements of Z_q are represented by their least nonnegative residues. -/

namespace Fips204

abbrev Bytes := List Nat
abbrev Poly := Array Nat
abbrev Vector := Array Poly
abbrev Matrix := Array Vector

def q : Nat := 8380417
def n : Nat := 256

inductive ParameterSet where
  | mlDsa44
  | mlDsa65
  | mlDsa87
  deriving DecidableEq

structure Params where
  k : Nat
  l : Nat
  eta : Nat
  tau : Nat
  gamma1 : Nat
  gamma2 : Nat
  omega : Nat
  lambda : Nat

def ParameterSet.params : ParameterSet → Params
  | .mlDsa44 => ⟨4, 4, 2, 39, 2^17, (q-1)/88, 80, 128⟩
  | .mlDsa65 => ⟨6, 5, 4, 49, 2^19, (q-1)/32, 55, 192⟩
  | .mlDsa87 => ⟨8, 7, 2, 60, 2^19, (q-1)/32, 75, 256⟩

def bitlen (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1
def Params.cLen (p : Params) : Nat := p.lambda / 4
def Params.zWidth (p : Params) : Nat := 1 + bitlen (p.gamma1 - 1)
def Params.etaWidth (p : Params) : Nat := bitlen (2 * p.eta)
def Params.w1Width (p : Params) : Nat := bitlen ((q - 1) / (2 * p.gamma2) - 1)
def Params.beta (p : Params) : Nat := p.tau * p.eta
def Params.pkLen (p : Params) : Nat := 32 + p.k * 320
def Params.skLen (p : Params) : Nat := 128 + 32 * ((p.l + p.k) * p.etaWidth + p.k * 13)
def Params.sigLen (p : Params) : Nat := p.cLen + p.l * 32 * p.zWidth + p.omega + p.k

def add (a b : Nat) : Nat := (a + b) % q
-- Natural-number addition recurses on its second argument. Keep the fixed
-- modulus first so reduction on a symbolic coefficient stays small.
def sub (a b : Nat) : Nat := (q + a - b) % q

theorem sub_eq_add_then_sub (a b : Nat) : sub a b = (a + q - b) % q := by
  unfold sub
  rw [Nat.add_comm q a]

def mul (a b : Nat) : Nat := (a * b) % q

def modQ (x : Int) : Nat := (x % (q : Int)).toNat

/-- Reduction into the half-open interval (-m/2,m/2]. -/
def centeredMod (m x : Nat) : Int :=
  let r := x % m
  if r > m / 2 then (r : Int) - m else r

def power2Round (x : Nat) : Nat × Int :=
  let low := centeredMod (2^13) x
  (((x : Int) - low).toNat / 2^13, low)

def decompose (gamma2 x : Nat) : Nat × Int :=
  let low := centeredMod (2 * gamma2) x
  let multiple := ((x : Int) - low).toNat
  if multiple = q - 1 then (0, low - 1) else (multiple / (2 * gamma2), low)

def highBits (gamma2 x : Nat) : Nat := (decompose gamma2 x).1
def lowBits (gamma2 x : Nat) : Int := (decompose gamma2 x).2
def makeHint (gamma2 delta x : Nat) : Nat :=
  if highBits gamma2 x = highBits gamma2 (add x delta) then 0 else 1
def useHint (gamma2 h x : Nat) : Nat :=
  let (high, low) := decompose gamma2 x
  let m := (q - 1) / (2 * gamma2)
  if h = 0 then high
  else if low > 0 then (high + 1) % m
  else (high + m - 1) % m

def within (bound : Nat) (w : Vector) : Bool :=
  w.all (fun a => a.all (fun x => (centeredMod q x).natAbs < bound))

def bitRev8 (i : Nat) : Nat :=
  (List.range 8).foldl (fun acc j => 2 * acc + (i >>> j) % 2) 0

def zeta (i : Nat) : Nat := 1753 ^ bitRev8 i % q
def zetas : Array Nat := (List.range n).toArray.map zeta

def ctButterfly (a b z : Nat) : Nat × Nat :=
  let t := mul z b
  (add a t, sub a t)

def gsButterfly (a b z : Nat) : Nat × Nat :=
  (add a b, mul z (sub a b))

def butterfly (inverse : Bool) (a b z : Nat) : Nat × Nat :=
  if inverse then gsButterfly a b z else ctButterfly a b z

def groupStep (inverse : Bool) (len z : Nat) (a : Poly) (j : Nat) : Poly :=
  let (lo, hi) := butterfly inverse a[j]! a[j+len]! z
  (a.set! j lo).set! (j+len) hi

def group (inverse : Bool) (len start z : Nat) (a : Poly) : Poly :=
  (List.range' start len).foldl (groupStep inverse len z) a

def layerStep (inverse : Bool) (len : Nat) (a : Poly) (b : Nat) : Poly :=
  let groups := n / (2 * len)
  let z := if inverse then q - zetas[2 * groups - 1 - b]! else zetas[groups + b]!
  group inverse len (2 * len * b) z a

def layer (inverse : Bool) (len : Nat) (a : Poly) : Poly :=
  (List.range (n / (2 * len))).foldl (layerStep inverse len) a

def ntt (a : Poly) : Poly :=
  [128, 64, 32, 16, 8, 4, 2, 1].foldl (fun a len => layer false len a) a

def nttInv (a : Poly) : Poly :=
  ([1, 2, 4, 8, 16, 32, 64, 128].foldl (fun a len => layer true len a) a).map
    (mul 8347681)

def zeroPoly : Poly := Array.replicate n 0
def map₂ (f : Nat → Nat → Nat) (a b : Poly) : Poly :=
  (List.range n).toArray.map (fun j => f a[j]! b[j]!)

def product (a b : Poly) : Poly := map₂ mul a b
def matrixProduct (a : Matrix) (v : Vector) : Vector :=
  a.map (fun row =>
    (List.range v.size).foldl (fun w j => map₂ add w (product row[j]! v[j]!)) zeroPoly)

def intToBytes (width value : Nat) : Bytes :=
  (List.range width).map (fun i => (value >>> (8 * i)) % 256)

def bytesToInt (b : Bytes) : Nat := b.foldr (fun x acc => x + 256 * acc) 0

def simpleBitPack (width : Nat) (a : Poly) : Bytes :=
  let word := a.toList.foldr (fun x acc => x + (acc <<< width)) 0
  intToBytes (32 * width) word

def bitPack (width upper : Nat) (a : Poly) : Bytes :=
  simpleBitPack width (a.map (fun x => ((upper : Int) - centeredMod q x).toNat))

def simpleBitUnpack (width : Nat) (input : Bytes) : Poly :=
  let word := bytesToInt input
  (List.range n).toArray.map (fun i => (word >>> (width * i)) % (2^width))

def bitUnpack (width upper : Nat) (input : Bytes) : Poly :=
  (simpleBitUnpack width input).map (fun (x : Nat) => modQ ((upper : Int) - (x : Int)))

def block (input : Bytes) (offset width : Nat) : Bytes := (input.drop offset).take width

def hintBitPack (p : Params) (h : Vector) : Bytes := Id.run do
  let mut indices := #[]
  let mut ends := #[]
  for row in h do
    for j in [:n] do
      if row[j]! == 1 then indices := indices.push j
    ends := ends.push indices.size
  return indices.toList ++ List.replicate (p.omega - indices.size) 0 ++ ends.toList

def hintBitUnpack (p : Params) (input : Bytes) : Option Vector := do
  let bytes := input.toArray
  let mut h := #[]
  let mut start := 0
  for row in [:p.k] do
    let limit := bytes[p.omega + row]!
    if limit < start || limit > p.omega then return ← none
    let mut bits := zeroPoly
    for j in [start:limit] do
      let index := bytes[j]!
      if j > start && bytes[j-1]! >= index then return ← none
      bits := bits.set! index 1
    h := h.push bits
    start := limit
  if (bytes.extract start p.omega).any (· != 0) then return ← none
  return h

end Fips204
