/-! Executable RFC 8439 §§2.1–2.8. Words are little endian. Poly1305 uses
unbounded natural numbers, independently of the machine limb representation. -/
namespace RFC8439

abbrev Bytes := List Nat
abbrev Word := BitVec 32
abbrev State := List Word

def le : Bytes → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs

def putLE (size x : Nat) : Bytes := (List.range size).map fun i => x / 256^i % 256

def wordAt (xs : Bytes) (i : Nat) : Word :=
  BitVec.ofNat 32 (le ((xs.drop i).take 4))

def initial (key nonce : Bytes) (counter : Nat) : State :=
  [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
   wordAt key 0, wordAt key 4, wordAt key 8, wordAt key 12,
   wordAt key 16, wordAt key 20, wordAt key 24, wordAt key 28,
   BitVec.ofNat 32 counter, wordAt nonce 0, wordAt nonce 4, wordAt nonce 8]

def quarter (s : State) (ai bi ci di : Nat) : State :=
  let a := s[ai]! + s[bi]!
  let d := (s[di]! ^^^ a).rotateLeft 16
  let c := s[ci]! + d
  let b := (s[bi]! ^^^ c).rotateLeft 12
  let a := a + b
  let d := (d ^^^ a).rotateLeft 8
  let c := c + d
  let b := (b ^^^ c).rotateLeft 7
  (((s.set ai a).set bi b).set ci c).set di d

def doubleRound (s : State) : State := Id.run do
  let s := quarter s 0 4 8 12
  let s := quarter s 1 5 9 13
  let s := quarter s 2 6 10 14
  let s := quarter s 3 7 11 15
  let s := quarter s 0 5 10 15
  let s := quarter s 1 6 11 12
  let s := quarter s 2 7 8 13
  return quarter s 3 4 9 14

def rounds : Nat → State → State
  | 0, s => s
  | i+1, s => rounds i (doubleRound s)

def block (k n : Bytes) (counter : Nat) : Bytes :=
  let s := initial k n counter
  let t := rounds 10 s
  (List.range 64).map fun i =>
    (s[i/4]! + t[i/4]!).toNat / 256^(i%4) % 256

def xorBlock (stream msg : Bytes) : Bytes := msg.mapIdx fun i b => b ^^^ stream[i]!

def crypt (key nonce : Bytes) (counter : Nat) (m : Bytes) : Bytes :=
  if m.isEmpty then [] else
    xorBlock (block key nonce counter) (m.take 64) ++ crypt key nonce (counter+1) (m.drop 64)
termination_by m.length
decreasing_by cases m <;> simp_all <;> omega

def prime : Nat := 2^130 - 5

def polyStep (r acc : Nat) (chunk : Bytes) : Nat :=
  ((acc + le chunk + 256^chunk.length) * r) % prime

def absorb (r acc : Nat) (m : Bytes) : Nat :=
  if m.isEmpty then acc else absorb r (polyStep r acc (m.take 16)) (m.drop 16)
termination_by m.length
decreasing_by cases m <;> simp_all <;> omega

def poly1305 (key m : Bytes) : Bytes :=
  let r := le (key.take 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff
  putLE 16 (absorb r 0 m + le ((key.drop 16).take 16))

def otk (k n : Bytes) := (block k n 0).take 32

def pad16 (m : Bytes) := List.replicate ((16 - m.length % 16) % 16) 0

def macData (aad c : Bytes) :=
  aad ++ pad16 aad ++ c ++ pad16 c ++ putLE 8 aad.length ++ putLE 8 c.length

def tag (k n aad c : Bytes) := poly1305 (otk k n) (macData aad c)

def sealAEAD (k n aad m : Bytes) :=
  let c := crypt k n 1 m
  c ++ tag k n aad c

def openAEAD (k n aad input : Bytes) : Option Bytes :=
  let len := input.length - 16
  let c := input.take len
  if input.length ≥ 16 && input.drop len == tag k n aad c then some (crypt k n 1 c) else none

end RFC8439
