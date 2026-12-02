/-! Executable X25519 on 32-byte strings, following RFC 7748 §5. -/
namespace RFC7748

private def p := 2^255 - 19

private def littleEndian (s : List Nat) : Nat :=
  s.foldr (fun b n => b + 256*n) 0

def decodeScalar25519 (s : List Nat) : Nat :=
  (littleEndian s &&& (2^254 - 8)) ||| 2^254

def decodeUCoordinate (s : List Nat) : Nat := (littleEndian s % 2^255) % p

-- Every operand is a canonical residue, so adding p before subtraction suffices.
private def sub (a b : Nat) := (a + p - b) % p
private def sq (a : Nat) := a*a % p

/-- Montgomery ladder. The final inversion uses binary exponentiation by p−2. -/
def x25519 (scalar u : List Nat) : List Nat := Id.run do
  let k := decodeScalar25519 scalar
  let x₁ := decodeUCoordinate u
  let mut x₂ := 1
  let mut z₂ := 0
  let mut x₃ := x₁
  let mut z₃ := 1
  let mut swap := false
  for i in [:255] do
    let bit := k.testBit (254-i)
    if swap != bit then
      (x₂, x₃) := (x₃, x₂)
      (z₂, z₃) := (z₃, z₂)
    swap := bit
    let a := (x₂ + z₂) % p
    let aa := sq a
    let b := sub x₂ z₂
    let bb := sq b
    let e := sub aa bb
    let c := (x₃ + z₃) % p
    let d := sub x₃ z₃
    let da := d*a % p
    let cb := c*b % p
    x₃ := sq (da + cb)
    z₃ := x₁ * sq (sub da cb) % p
    x₂ := aa*bb % p
    z₂ := e*(aa + 121665*e) % p
  if swap then
    (x₂, z₂) := (x₃, z₃)
  let x := x₂ * Nat.powMod z₂ (p-2) p % p
  return (List.range 32).map fun i => (x >>> (8*i)) % 256

end RFC7748
