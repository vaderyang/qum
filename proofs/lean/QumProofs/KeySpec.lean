import QumProofs.HmacSpec
import QumProofs.Fips204
import QumProofs.Fips205

namespace QumV3

abbrev Bytes := List Nat
def domain (s : String) : Bytes := s.toList.map Char.toNat ++ [0]
def u16 (n : Nat) : Bytes := [n / 256 % 256, n % 256]
def u32 (n : Nat) : Bytes := [n / 2^24 % 256, n / 2^16 % 256, n / 256 % 256, n % 256]

inductive KeyAlgorithm where
  | xwing | mlkem1024 | mldsa65 | mldsa87
  | slhdsaShake128s | slhdsaShake192s | slhdsaShake256s | mldsa87SlhDsaShake256s
  deriving DecidableEq, Repr, Inhabited

namespace KeyAlgorithm
def id : KeyAlgorithm → Nat
  | .xwing => 1 | .mlkem1024 => 2 | .mldsa65 => 0x101 | .mldsa87 => 0x102
  | .slhdsaShake128s => 0x103 | .slhdsaShake192s => 0x104 | .slhdsaShake256s => 0x105
  | .mldsa87SlhDsaShake256s => 0x106
def publicLen : KeyAlgorithm → Nat
  | .xwing => 1216 | .mlkem1024 => 1568 | .mldsa65 => 1952 | .mldsa87 => 2592
  | .slhdsaShake128s => 32 | .slhdsaShake192s => 48 | .slhdsaShake256s => 64
  | .mldsa87SlhDsaShake256s => 2656
def seedLen : KeyAlgorithm → Nat
  | .mlkem1024 => 64
  | .slhdsaShake128s => 48 | .slhdsaShake192s => 72 | .slhdsaShake256s => 96
  | .mldsa87SlhDsaShake256s => 128 | _ => 32
def decode : Nat → Nat → Option KeyAlgorithm
  | 0, 1 => some .xwing | 0, 2 => some .mlkem1024
  | 1, 1 => some .mldsa65 | 1, 2 => some .mldsa87
  | 1, 3 => some .slhdsaShake128s | 1, 4 => some .slhdsaShake192s | 1, 5 => some .slhdsaShake256s
  | 1, 6 => some .mldsa87SlhDsaShake256s | _, _ => none
end KeyAlgorithm

private def slhKeyGen (set : Fips205.ParameterSet) (seed : Bytes) : Option (Bytes × Bytes) :=
  let n := set.params.n
  Fips205.keygenInternal set (seed.take n) ((seed.drop n).take n) (seed.drop (2*n))

/-- Expand the exact ordered signing seeds into raw public and private bytes. -/
def signingKeyGen (alg : KeyAlgorithm) (seed : Bytes) : Option (Bytes × Bytes) := do
  guard (seed.length == alg.seedLen)
  match alg with
  | .mldsa65 => Fips204.keyGenInternal .mlDsa65 seed
  | .mldsa87 => Fips204.keyGenInternal .mlDsa87 seed
  | .slhdsaShake128s => slhKeyGen .shake128s seed
  | .slhdsaShake192s => slhKeyGen .shake192s seed
  | .slhdsaShake256s => slhKeyGen .shake256s seed
  | .mldsa87SlhDsaShake256s =>
    let (mpk,msk) ← Fips204.keyGenInternal .mlDsa87 (seed.take 32)
    let (spk,ssk) ← slhKeyGen .shake256s (seed.drop 32)
    return (mpk ++ spk, msk ++ ssk)
  | _ => none

private def coefficients : Bytes → Bool
  | [] => true
  | a :: b :: c :: rest =>
    (a + (b % 16) * 256 < 3329) && (b / 16 + c * 16 < 3329) && coefficients rest
  | _ => false

private def littleNat (bs : Bytes) := bs.foldr (fun b v => b + 256*v) 0
def enrolled (alg : KeyAlgorithm) (pk : Bytes) : Bool :=
  (pk.length == alg.publicLen) && pk.all (· < 256) && match alg with
  | .xwing => coefficients (pk.take 1152) && littleNat (pk.drop 1184) < 2^255 - 19
  | .mlkem1024 => coefficients (pk.take 1536)
  | _ => true

def publicFile (alg : KeyAlgorithm) (pk : Bytes) : Bytes :=
  [0x51, 0x50, 0x4b, 1] ++ u16 alg.id ++ u16 alg.publicLen ++ pk

def parsePublic : Bytes → Option (KeyAlgorithm × Bytes)
  | 0x51 :: 0x50 :: 0x4b :: 1 :: a :: b :: hi :: lo :: pk => do
    let alg ← KeyAlgorithm.decode a b
    if [hi,lo] == u16 alg.publicLen && enrolled alg pk then some (alg,pk) else none
  | _ => none

def fingerprint (alg : KeyAlgorithm) (pk : Bytes) : Bytes :=
  Fips202.sha3_512 (domain "QUM public key fingerprint v1" ++ publicFile alg pk)

theorem parse_publicFile (alg : KeyAlgorithm) (pk : Bytes) (h : enrolled alg pk = true) :
    parsePublic (publicFile alg pk) = some (alg, pk) := by
  cases alg <;> simpa [publicFile, parsePublic, u16, KeyAlgorithm.publicLen,
    KeyAlgorithm.id, KeyAlgorithm.decode] using h

theorem publicFile_injective {a b : KeyAlgorithm} {p q : Bytes}
    (hp : enrolled a p = true) (hq : enrolled b q = true) (h : publicFile a p = publicFile b q) :
    a = b ∧ p = q := by
  have e := congrArg parsePublic h
  simpa [parse_publicFile _ _ hp, parse_publicFile _ _ hq] using e

/-- The entire canonical QPK encoding is the input bound by the fingerprint. -/
theorem fingerprint_input_injective {a b : KeyAlgorithm} {p q : Bytes}
    (hp : enrolled a p = true) (hq : enrolled b q = true)
    (h : domain "QUM public key fingerprint v1" ++ publicFile a p =
         domain "QUM public key fingerprint v1" ++ publicFile b q) : a = b ∧ p = q :=
  publicFile_injective hp hq (List.append_cancel_left h)

structure Protection where
  memory : Nat
  passes : Nat
  lanes : Nat
  deriving DecidableEq, Repr

def Protection.valid (p : Protection) : Bool :=
  decide (65536 ≤ p.memory ∧ p.memory ≤ 262144 ∧ 3 ≤ p.passes ∧ p.passes ≤ 6 ∧
    1 ≤ p.lanes ∧ p.lanes ≤ 4 ∧ p.memory % (4*p.lanes) = 0)

private def n32 (a b c d : Nat) := ((a*256 + b)*256 + c)*256 + d
structure Locked where
  alg : KeyAlgorithm
  params : Protection
  salt : Bytes
  nonce : Bytes
  wrapped : Bytes
  deriving DecidableEq

def Locked.header (k : Locked) : Bytes :=
  [0x51,0x53,0x4b,1] ++ u16 k.alg.id ++ u16 1 ++ u32 0x13 ++
    u32 k.params.memory ++ u32 k.params.passes ++ u32 k.params.lanes ++ k.salt ++ k.nonce
def Locked.encode (k : Locked) := k.header ++ k.wrapped

def parseSecret : Bytes → Option Locked
  | 0x51::0x53::0x4b::1::a::b::0::1::0::0::0::0x13::m0::m1::m2::m3::
      t0::t1::t2::t3::l0::l1::l2::l3::rest => do
    let alg ← KeyAlgorithm.decode a b
    let p := Protection.mk (n32 m0 m1 m2 m3) (n32 t0 t1 t2 t3) (n32 l0 l1 l2 l3)
    if p.valid && rest.length == 16 + 12 + alg.seedLen + 16 then
      some ⟨alg, p, rest.take 16, (rest.drop 16).take 12, rest.drop 28⟩
    else none
  | _ => none

private theorem n32_u32 (n : Nat) (h : n < 2^32) :
    n32 (n/2^24%256) (n/2^16%256) (n/256%256) (n%256) = n := by
  simp only [n32]
  omega

theorem parse_lockedFile (k : Locked) (hp : k.params.valid = true)
    (hs : k.salt.length = 16) (hn : k.nonce.length = 12) (hw : k.wrapped.length = k.alg.seedLen + 16) :
    parseSecret k.encode = some k := by
  obtain ⟨alg, ⟨m,t,l⟩, salt,nonce,wrapped⟩ := k
  change (Protection.mk m t l).valid = true at hp
  have bounds := of_decide_eq_true hp
  dsimp only at bounds
  have hm : m < 2^32 := by rcases bounds with ⟨_,hm,_⟩; omega
  have ht : t < 2^32 := by rcases bounds with ⟨_,_,_,ht,_⟩; omega
  have hl : l < 2^32 := by rcases bounds with ⟨_,_,_,_,_,hl,_⟩; omega
  change salt.length = 16 at hs
  change nonce.length = 12 at hn
  change wrapped.length = alg.seedLen + 16 at hw
  have takeSalt : (salt ++ nonce ++ wrapped).take 16 = salt := by rw [List.append_assoc, ← hs, List.take_append_length]
  have dropSalt : (salt ++ nonce ++ wrapped).drop 16 = nonce ++ wrapped := by rw [List.append_assoc, ← hs, List.drop_left]
  have takeNonce : ((salt ++ nonce ++ wrapped).drop 16).take 12 = nonce := by rw [dropSalt, ← hn, List.take_append_length]
  have dropNonce : (salt ++ nonce ++ wrapped).drop 28 = wrapped := by
    rw [show 28 = 16 + 12 by rfl, ← List.drop_drop, dropSalt, ← hn, List.drop_left]
  rw [List.append_assoc] at dropNonce
  cases alg <;> simp [Locked.encode, Locked.header, u16, u32, KeyAlgorithm.id, parseSecret, KeyAlgorithm.decode,
    n32_u32 _ hm, n32_u32 _ ht, n32_u32 _ hl, hp, hs, hn, hw, KeyAlgorithm.seedLen, dropNonce, List.append_assoc] at *

/-- The callback denotes Argon2id v0x13 with empty secret and associated data and 32 output bytes. -/
def unlock (derive : Bytes → Bytes → Protection → Bytes)
    (openAead : Bytes → Bytes → Bytes → Bytes → Option Bytes) (file password : Bytes) : Option Bytes := do
  let k ← parseSecret file
  if password.isEmpty || password.length > 1024 then none else
    openAead (derive password k.salt k.params) k.nonce (domain "QUM secret key v1" ++ k.header) k.wrapped

theorem reject_before_derive (file password : Bytes) (h : parseSecret file = none) (derive openAead) :
    unlock derive openAead file password = none := by simp [unlock, h]

end QumV3
