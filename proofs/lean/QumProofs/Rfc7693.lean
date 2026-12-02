import QumProofs.Rfc8439

/-! Unkeyed BLAKE2b (RFC 7693 §§2–3 and Appendix C).
    Words are 64-bit bitvectors and the streaming state retains the final block. -/

namespace RFC7693

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev Bytes := List Byte

def iv : List Word :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

def sigma : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
   [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
   [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
   [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
   [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
   [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
   [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
   [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
   [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

def mix (v : List Word) (a b c d : Nat) (x y : Word) : List Word :=
  let v := v.set a (v[a]! + v[b]! + x)
  let v := v.set d ((v[d]! ^^^ v[a]!).rotateRight 32)
  let v := v.set c (v[c]! + v[d]!)
  let v := v.set b ((v[b]! ^^^ v[c]!).rotateRight 24)
  let v := v.set a (v[a]! + v[b]! + y)
  let v := v.set d ((v[d]! ^^^ v[a]!).rotateRight 16)
  let v := v.set c (v[c]! + v[d]!)
  v.set b ((v[b]! ^^^ v[c]!).rotateRight 63)

def round (m v : List Word) (r : Nat) : List Word :=
  let s := sigma[r % 10]!
  let v := mix v 0 4 8 12 m[s[0]!]! m[s[1]!]!
  let v := mix v 1 5 9 13 m[s[2]!]! m[s[3]!]!
  let v := mix v 2 6 10 14 m[s[4]!]! m[s[5]!]!
  let v := mix v 3 7 11 15 m[s[6]!]! m[s[7]!]!
  let v := mix v 0 5 10 15 m[s[8]!]! m[s[9]!]!
  let v := mix v 1 6 11 12 m[s[10]!]! m[s[11]!]!
  let v := mix v 2 7 8 13 m[s[12]!]! m[s[13]!]!
  mix v 3 4 9 14 m[s[14]!]! m[s[15]!]!

def rounds (m v : List Word) (r : Nat) : Nat → List Word
  | 0 => v
  | n + 1 => rounds m (round m v r) (r+1) n

def workVector (h : List Word) (count : Nat) (last : Bool) : List Word :=
  let v := h ++ iv
  let v := v.set 12 (v[12]! ^^^ BitVec.ofNat 64 count)
  let v := v.set 13 (v[13]! ^^^ BitVec.ofNat 64 (count / 2^64))
  if last then v.set 14 (~~~v[14]!) else v

def feedForward (h v : List Word) : List Word :=
  (List.range 8).map fun i => h[i]! ^^^ v[i]! ^^^ v[i+8]!

/-- The §3.2 compression function F, with the full 128-bit byte counter. -/
def compress (h m : List Word) (count : Nat) (last : Bool) : List Word :=
  feedForward h (rounds m (workVector h count last) 0 12)

/-- Eight consecutive little-endian bytes make up one word. -/
def wordAt (data : Bytes) (i : Nat) : Word :=
  BitVec.ofNat 64 (RFC8439.le ((List.range' i 8).map fun j => data[j]!.toNat))

def words (data : Bytes) (n : Nat) : List Word :=
  (List.range n).map fun i => wordAt data (8*i)

def byteAt (state : List Word) (i : Nat) : Byte :=
  BitVec.ofNat 8 (state[i / 8]!.toNat / 2^(8*(i % 8)))

def bytes (state : List Word) (n : Nat) : Bytes :=
  (List.range n).map (byteAt state)

structure State where
  h : List Word
  pending : Bytes
  compressed : Nat

def init (n : Nat) : State :=
  ⟨iv.set 0 (iv[0]! ^^^ 0x01010000 ^^^ BitVec.ofNat 64 n), [], 0⟩

def absorbByte (s : State) (b : Byte) : State :=
  if s.pending.length = 128 then
    let count := s.compressed + 128
    ⟨compress s.h (words s.pending 16) count false, [b], count⟩
  else
    { s with pending := s.pending ++ [b] }

def update (s : State) (data : Bytes) : State := data.foldl absorbByte s

def finish (s : State) (n : Nat) : Bytes :=
  let padded := s.pending ++ List.replicate (128 - s.pending.length) 0
  bytes (compress s.h (words padded 16) (s.compressed + s.pending.length) true) n

/-- Sequential BLAKE2b with an empty key and an output length in 1–64. -/
def hash (data : Bytes) (n : Nat) : Bytes := finish (update (init n) data) n

end RFC7693
