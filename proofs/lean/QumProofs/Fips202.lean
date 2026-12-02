/-! Byte-oriented FIPS 202 (§§3–6). Lane (x,y) is word x + 5*y, with bit z
    at weight 2^z. Message and output lengths in this interface are in bytes. -/
namespace Fips202

abbrev State := Array UInt64

def rot (w : UInt64) (n : Nat) : UInt64 :=
  (w <<< n.toUInt64) ||| (w >>> ((64 - n) % 64).toUInt64)

def lane (a : State) (x y : Nat) : UInt64 := a[x + 5*y]!

-- Table 2 (offsets reduced modulo 64), in lane order.
def offsets : Array Nat := #[
   0,  1, 62, 28, 27, 36, 44,  6, 55, 20,  3, 10, 43,
  25, 39, 41, 45, 15, 21,  8, 18,  2, 61, 56, 14]

-- RC from Algorithm 5, for the 24 rounds of Keccak-f[1600].
def rc : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def round (a : State) (constant : UInt64) : State := Id.run do
  -- θ (Algorithm 1): column parities and their contribution to each lane.
  let c := (Array.range 5).map fun x =>
    lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := (Array.range 5).map fun x => c[(x+4)%5]! ^^^ rot c[(x+1)%5]! 1
  -- ρ, π (Algorithms 2–3): rotate, then send (x,y) to (y,2x+3y).
  let mut b := Array.replicate 25 (0 : UInt64)
  for y in [:5] do
    for x in [:5] do
      b := b.set! (y + 5*((2*x+3*y)%5)) (rot (lane a x y ^^^ d[x]!) offsets[x+5*y]!)
  -- χ, ι (Algorithms 4 and 6).
  let mut out := b
  for y in [:5] do
    for x in [:5] do
      out := out.set! (x+5*y) (lane b x y ^^^ ((~~~lane b ((x+1)%5) y) &&& lane b ((x+2)%5) y))
  return out.set! 0 (out[0]! ^^^ constant)

def keccakF1600 (a : State) : State := rc.foldl round a

/-- Algorithm 8 (absorption) and pad10*1. The delimiter contains the domain
    bits and the first pad bit. The last pad bit can occupy that same byte. -/
def absorb (rate delimiter : Nat) (msg : List Nat) : State := Id.run do
  let n := rate - msg.length % rate
  let pad := if n = 1 then [delimiter ||| 0x80]
             else delimiter :: List.replicate (n-2) 0 ++ [0x80]
  let bytes := (msg ++ pad).toArray
  let mut a := Array.replicate 25 (0 : UInt64)
  for block in [:bytes.size / rate] do
    for i in [:rate] do
      let w := bytes[block*rate+i]!.toUInt64 <<< (8*(i%8)).toUInt64
      a := a.set! (i/8) (a[i/8]! ^^^ w)
    a := keccakF1600 a
  return a

def rateBytes (a : State) (len : Nat) : List Nat :=
  (List.range len).map fun i => ((a[i/8]! >>> (8*(i%8)).toUInt64) &&& 255).toNat

/-- Algorithm 8 (squeezing): the first block comes from the absorbed state.
    Advance by one permutation between successive output blocks. -/
def sponge (rate delimiter : Nat) (msg : List Nat) (len : Nat) : List Nat := Id.run do
  let mut a := absorb rate delimiter msg
  let mut out := #[]
  for i in [:(len + rate - 1) / rate] do
    if i > 0 then a := keccakF1600 a
    out := out ++ (rateBytes a (min rate (len - i*rate))).toArray
  return out.toList

def sha3_256 (msg : List Nat) := sponge 136 0x06 msg 32
def sha3_512 (msg : List Nat) := sponge 72 0x06 msg 64
def shake128 (msg : List Nat) (len : Nat) := sponge 168 0x1f msg len
def shake256 (msg : List Nat) (len : Nat) := sponge 136 0x1f msg len

end Fips202
