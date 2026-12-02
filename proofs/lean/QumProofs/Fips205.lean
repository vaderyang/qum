import QumProofs.Fips202

/-! Executable byte-oriented FIPS 205 specification for the six Table 2 SHAKE
    parameter sets. Hashes are the FIPS 202 functions of concatenated byte
    strings. The public wrappers in §10 are for pure SLH-DSA. -/
namespace Fips205

abbrev Bytes := List Nat

inductive ParameterSet
  | shake128s | shake128f | shake192s | shake192f | shake256s | shake256f
  deriving DecidableEq, Repr

structure Params where
  n : Nat
  d : Nat
  hPrime : Nat
  a : Nat
  k : Nat

def ParameterSet.params : ParameterSet → Params
  | .shake128s => ⟨16, 7, 9, 12, 14⟩
  | .shake128f => ⟨16, 22, 3, 6, 33⟩
  | .shake192s => ⟨24, 7, 9, 14, 17⟩
  | .shake192f => ⟨24, 22, 3, 8, 33⟩
  | .shake256s => ⟨32, 8, 8, 14, 22⟩
  | .shake256f => ⟨32, 17, 4, 9, 35⟩

def Params.len (p : Params) : Nat := 2 * p.n + 3
def Params.xmssLen (p : Params) : Nat := (p.len + p.hPrime) * p.n
def Params.forsLen (p : Params) : Nat := p.k * (1 + p.a) * p.n
def Params.sigLen (p : Params) : Nat := p.n + p.forsLen + p.d * p.xmssLen
def Params.mdLen (p : Params) : Nat := (p.k * p.a + 7) / 8
def Params.treeBits (p : Params) : Nat := (p.d - 1) * p.hPrime
def Params.treeLen (p : Params) : Nat := (p.treeBits + 7) / 8
def Params.leafLen (p : Params) : Nat := (p.hPrime + 7) / 8
def Params.digestLen (p : Params) : Nat := p.mdLen + p.treeLen + p.leafLen

def chunk (xs : Bytes) (i len : Nat) : Bytes := (xs.drop i).take len

/-- Algorithm 2. -/
def toInt (xs : Bytes) : Nat := xs.foldl (fun acc b => 256 * acc + b) 0

/-- Algorithm 3. -/
def toByte (x n : Nat) : Bytes :=
  (List.range n).map fun i => (x >>> (8 * (n - 1 - i))) % 256

/-- The first j bits beginning at position start, interpreted big-endian. -/
def digit (xs : Bytes) (start : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let bit := start + j
    2 * digit xs start j + (xs[bit / 8]! >>> (7 - bit % 8)) % 2

/-- Algorithm 4. -/
def base2b (xs : Bytes) (b count : Nat) : List Nat :=
  (List.range count).map fun i => digit xs (i * b) b

structure TreeAddress where
  layer : Nat
  tree : Nat

/-- §4.2 and Table 1. Each call replaces the type-dependent words. -/
def address (base : TreeAddress) (kind keyPair word1 word2 : Nat) : Bytes :=
  toByte base.layer 4 ++ toByte base.tree 12 ++ toByte kind 4 ++
    toByte keyPair 4 ++ toByte word1 4 ++ toByte word2 4

/-- §11.1, the common SHAKE form of PRF, F, H, and T. -/
def hash (pkSeed : Bytes) (adrs : Bytes) (input : Bytes) : Bytes :=
  Fips202.shake256 (pkSeed ++ adrs ++ input) pkSeed.length

/-- Algorithm 5. The second counter is the number of steps. -/
def chain (pkSeed : Bytes) (base : TreeAddress) (keyPair index start : Nat)
    (value : Bytes) : Nat → Bytes
  | 0 => value
  | steps + 1 =>
    chain pkSeed base keyPair index (start + 1)
      (hash pkSeed (address base 0 keyPair index start) value) steps

def wotsDigits (p : Params) (msg : Bytes) : List Nat :=
  let msgDigits := base2b msg 4 (2 * p.n)
  let checksum := (msgDigits.map (15 - ·)).sum
  msgDigits ++ base2b (toByte (checksum * 16) 2) 4 3

def wotsSk (skSeed pkSeed : Bytes) (base : TreeAddress) (keyPair i : Nat) : Bytes :=
  hash pkSeed (address base 5 keyPair i 0) skSeed

/-- Algorithm 6. -/
def wotsPkGen (p : Params) (skSeed pkSeed : Bytes) (base : TreeAddress) (keyPair : Nat) : Bytes :=
  let ends := (List.range p.len).flatMap fun i =>
    chain pkSeed base keyPair i 0 (wotsSk skSeed pkSeed base keyPair i) 15
  hash pkSeed (address base 1 keyPair 0 0) ends

/-- Algorithm 7. -/
def wotsSign (p : Params) (skSeed pkSeed : Bytes) (base : TreeAddress) (keyPair : Nat)
    (msg : Bytes) : Bytes :=
  let digits := wotsDigits p msg
  (List.range p.len).flatMap fun i =>
    chain pkSeed base keyPair i 0 (wotsSk skSeed pkSeed base keyPair i) digits[i]!

/-- Algorithm 8. -/
def wotsPkFromSig (p : Params) (pkSeed : Bytes) (base : TreeAddress) (keyPair : Nat)
    (msg sig : Bytes) : Bytes :=
  let digits := wotsDigits p msg
  let ends := (List.range p.len).flatMap fun i =>
    chain pkSeed base keyPair i digits[i]! (chunk sig (i * p.n) p.n) (15 - digits[i]!)
  hash pkSeed (address base 1 keyPair 0 0) ends

/-- Algorithm 9. -/
def xmssNode (p : Params) (skSeed pkSeed : Bytes) (base : TreeAddress) (i : Nat) : Nat → Bytes
  | 0 => wotsPkGen p skSeed pkSeed base i
  | height + 1 =>
    let left := xmssNode p skSeed pkSeed base (2 * i) height
    let right := xmssNode p skSeed pkSeed base (2 * i + 1) height
    hash pkSeed (address base 2 0 (height + 1) i) (left ++ right)

/-- Algorithm 10. -/
def xmssSign (p : Params) (skSeed pkSeed : Bytes) (base : TreeAddress) (leaf : Nat)
    (msg : Bytes) : Bytes :=
  let auth := (List.range p.hPrime).flatMap fun j =>
    xmssNode p skSeed pkSeed base ((leaf >>> j) ^^^ 1) j
  wotsSign p skSeed pkSeed base leaf msg ++ auth

def authRoot (pkSeed : Bytes) (base : TreeAddress) (kind keyPair height idx : Nat)
    (node auth : Bytes) : Nat → Bytes
  | 0 => node
  | remaining + 1 =>
    let parent := idx / 2
    let sibling := auth.take pkSeed.length
    let input := if idx % 2 == 0 then node ++ sibling else sibling ++ node
    let root := hash pkSeed (address base kind keyPair height parent) input
    authRoot pkSeed base kind keyPair (height + 1) parent root (auth.drop pkSeed.length) remaining

/-- Algorithm 11. -/
def xmssPkFromSig (p : Params) (pkSeed : Bytes) (base : TreeAddress) (leaf : Nat)
    (msg sig : Bytes) : Bytes :=
  let offset := p.len * p.n
  let node := wotsPkFromSig p pkSeed base leaf msg (sig.take offset)
  authRoot pkSeed base 2 0 1 leaf node (sig.drop offset) p.hPrime

def htSignFrom (p : Params) (skSeed pkSeed : Bytes) (layer tree leaf : Nat)
    (msg : Bytes) : Nat → Bytes
  | 0 => []
  | remaining + 1 =>
    let base : TreeAddress := ⟨layer, tree⟩
    let sig := xmssSign p skSeed pkSeed base leaf msg
    if remaining == 0 then sig else
      let root := xmssPkFromSig p pkSeed base leaf msg sig
      sig ++ htSignFrom p skSeed pkSeed (layer + 1) (tree >>> p.hPrime)
        (tree % 2^p.hPrime) root remaining

/-- Algorithm 12. -/
def htSign (p : Params) (skSeed pkSeed : Bytes) (tree leaf : Nat) (msg : Bytes) : Bytes :=
  htSignFrom p skSeed pkSeed 0 tree leaf msg p.d

def htRoot (p : Params) (pkSeed : Bytes) (layer tree leaf : Nat) (msg sig : Bytes) : Nat → Bytes
  | 0 => msg
  | remaining + 1 =>
    let root := xmssPkFromSig p pkSeed ⟨layer, tree⟩ leaf msg (sig.take p.xmssLen)
    htRoot p pkSeed (layer + 1) (tree >>> p.hPrime) (tree % 2^p.hPrime) root
      (sig.drop p.xmssLen) remaining

/-- Algorithm 13. -/
def htVerify (p : Params) (pkSeed : Bytes) (tree leaf : Nat) (msg sig expectedRoot : Bytes) : Bool :=
  htRoot p pkSeed 0 tree leaf msg sig p.d == expectedRoot

/-- Algorithm 14. -/
def forsSkGen (skSeed pkSeed : Bytes) (base : TreeAddress) (keyPair i : Nat) : Bytes :=
  hash pkSeed (address base 6 keyPair 0 i) skSeed

/-- Algorithm 15. -/
def forsNode (p : Params) (skSeed pkSeed : Bytes) (base : TreeAddress) (keyPair i : Nat) :
    Nat → Bytes
  | 0 => hash pkSeed (address base 3 keyPair 0 i) (forsSkGen skSeed pkSeed base keyPair i)
  | height + 1 =>
    let left := forsNode p skSeed pkSeed base keyPair (2 * i) height
    let right := forsNode p skSeed pkSeed base keyPair (2 * i + 1) height
    hash pkSeed (address base 3 keyPair (height + 1) i) (left ++ right)

/-- Algorithm 16. -/
def forsSign (p : Params) (skSeed pkSeed : Bytes) (base : TreeAddress) (keyPair : Nat)
    (md : Bytes) : Bytes :=
  let indices := base2b md p.a p.k
  (List.range p.k).flatMap fun i =>
    let idx := i * 2^p.a + indices[i]!
    forsSkGen skSeed pkSeed base keyPair idx ++
      (List.range p.a).flatMap (fun j => forsNode p skSeed pkSeed base keyPair ((idx >>> j) ^^^ 1) j)

/-- Algorithm 17. -/
def forsPkFromSig (p : Params) (pkSeed : Bytes) (base : TreeAddress) (keyPair : Nat)
    (md sig : Bytes) : Bytes :=
  let indices := base2b md p.a p.k
  let roots := (List.range p.k).flatMap fun i =>
    let idx := i * 2^p.a + indices[i]!
    let pos := i * (1 + p.a) * p.n
    let node := hash pkSeed (address base 3 keyPair 0 idx) (chunk sig pos p.n)
    authRoot pkSeed base 3 keyPair 1 idx node (chunk sig (pos + p.n) (p.a * p.n)) p.a
  hash pkSeed (address base 4 keyPair 0 0) roots

def digestIndices (p : Params) (digest : Bytes) : Bytes × Nat × Nat :=
  (digest.take p.mdLen,
    toInt (chunk digest p.mdLen p.treeLen) % (2^p.treeBits),
    toInt (chunk digest (p.mdLen + p.treeLen) p.leafLen) % (2^p.hPrime))

/-- Algorithm 18, encoded keys in public, private order. -/
def keygenInternal (set : ParameterSet) (skSeed skPrf pkSeed : Bytes) : Option (Bytes × Bytes) :=
  let p := set.params
  if skSeed.length != p.n || skPrf.length != p.n || pkSeed.length != p.n then none else
    let root := xmssNode p skSeed pkSeed ⟨p.d - 1, 0⟩ 0 p.hPrime
    let pk := pkSeed ++ root
    some (pk, skSeed ++ skPrf ++ pk)

/-- Algorithm 19. Omitted additional randomness is represented by none. -/
def signInternal (set : ParameterSet) (sk msg : Bytes) (addRand : Option Bytes) : Option Bytes :=
  let p := set.params
  if sk.length != 4 * p.n then none else
    let skSeed := sk.take p.n
    let skPrf := chunk sk p.n p.n
    let pk := sk.drop (2 * p.n)
    let pkSeed := pk.take p.n
    let optRand := addRand.getD pkSeed
    if optRand.length != p.n then none else
      let r := Fips202.shake256 (skPrf ++ optRand ++ msg) p.n
      let (md, tree, leaf) := digestIndices p (Fips202.shake256 (r ++ pk ++ msg) p.digestLen)
      let base : TreeAddress := ⟨0, tree⟩
      let forsSig := forsSign p skSeed pkSeed base leaf md
      let forsPk := forsPkFromSig p pkSeed base leaf md forsSig
      some (r ++ forsSig ++ htSign p skSeed pkSeed tree leaf forsPk)

/-- Algorithm 20. -/
def verifyInternal (set : ParameterSet) (pk msg sig : Bytes) : Bool :=
  let p := set.params
  if pk.length != 2 * p.n || sig.length != p.sigLen then false else
    let pkSeed := pk.take p.n
    let pkRoot := pk.drop p.n
    let r := sig.take p.n
    let (md, tree, leaf) := digestIndices p (Fips202.shake256 (r ++ pk ++ msg) p.digestLen)
    let forsPk := forsPkFromSig p pkSeed ⟨0, tree⟩ leaf md (chunk sig p.n p.forsLen)
    htVerify p pkSeed tree leaf forsPk (sig.drop (p.n + p.forsLen)) pkRoot

def sign (set : ParameterSet) (sk msg ctx : Bytes) (addRand : Option Bytes) : Option Bytes :=
  if ctx.length > 255 then none else signInternal set sk ([0, ctx.length] ++ ctx ++ msg) addRand

def verify (set : ParameterSet) (pk msg ctx sig : Bytes) : Bool :=
  if ctx.length > 255 then false else verifyInternal set pk ([0, ctx.length] ++ ctx ++ msg) sig

end Fips205
