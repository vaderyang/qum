import QumProofs.Rfc7693

/-! RFC 9106 Argon2id, version 0x13. The memory is a lane-major list of
    blocks, with a block represented by 128 little-endian 64-bit words. -/

namespace RFC9106

open RFC7693 (Word Byte Bytes)
abbrev Block := List Word
abbrev Memory := List Block

def zero : Block := List.replicate 128 0
def xorBlock (x y : Block) : Block := List.zipWith (· ^^^ ·) x y

def blamka (a b : Word) : Word :=
  let p := (a.setWidth 32).setWidth 64 * (b.setWidth 32).setWidth 64
  a + b + (p + p)

def mix (v : List Word) (a b c d : Nat) : List Word :=
  let v := v.set a (blamka v[a]! v[b]!)
  let v := v.set d ((v[d]! ^^^ v[a]!).rotateRight 32)
  let v := v.set c (blamka v[c]! v[d]!)
  let v := v.set b ((v[b]! ^^^ v[c]!).rotateRight 24)
  let v := v.set a (blamka v[a]! v[b]!)
  let v := v.set d ((v[d]! ^^^ v[a]!).rotateRight 16)
  let v := v.set c (blamka v[c]! v[d]!)
  v.set b ((v[b]! ^^^ v[c]!).rotateRight 63)

/-- The permutation P of one row or column of eight 16-byte registers. -/
def permute (v : List Word) : List Word :=
  let v := mix v 0 4 8 12
  let v := mix v 1 5 9 13
  let v := mix v 2 6 10 14
  let v := mix v 3 7 11 15
  let v := mix v 0 5 10 15
  let v := mix v 1 6 11 12
  let v := mix v 2 7 8 13
  mix v 3 4 9 14

def registerWord (start stride i : Nat) : Nat := start + stride * (i / 2) + i % 2

def permuteRegisters (b : Block) (start stride : Nat) : Block :=
  let index := registerWord start stride
  let selected := (List.range 16).map fun i => b[index i]!
  let changed := permute selected
  (List.range 16).foldl (fun acc i => acc.set (index i) changed[i]!) b

/-- The §3.5 compression G uses P on each row and then on each column. -/
def compress (x y : Block) : Block :=
  let r := xorBlock x y
  let q := (List.range 8).foldl (fun b i => permuteRegisters b (16*i) 2) r
  let z := (List.range 8).foldl (fun b i => permuteRegisters b (2*i) 16) q
  xorBlock z r

def le32 (n : Nat) : Bytes :=
  let word := BitVec.ofNat 32 n
  (List.range 4).map fun i => (word >>> (8*i)).setWidth 8

def lengthField (data : Bytes) : Bytes := le32 data.length ++ data

def initialHash (password salt secret ad : Bytes) (t m p n : Nat) : Bytes :=
  RFC7693.hash (([p,n,m,t,0x13,2].flatMap le32) ++
    ([password,salt,secret,ad].flatMap lengthField)) 64

/-- Continue H′ after emitting the 32-byte prefix of the supplied digest. -/
def longTail (digest : Bytes) (remaining : Nat) : Bytes :=
  if remaining ≤ 64 then RFC7693.hash digest remaining
  else
    let next := RFC7693.hash digest 64
    next.take 32 ++ longTail next (remaining-32)
termination_by remaining
decreasing_by omega

/-- Variable-length hash H′, §3.3. -/
def hashLong (data : Bytes) (n : Nat) : Bytes :=
  let input := le32 n ++ data
  if n ≤ 64 then RFC7693.hash input n
  else
    let first := RFC7693.hash input 64
    first.take 32 ++ longTail first (n-32)

def initialBlock (h0 : Bytes) (i lane : Nat) : Block :=
  RFC7693.words (hashLong (h0 ++ le32 i ++ le32 lane) 1024) 128

def initializeMemory (h0 : Bytes) (p s : Nat) : Memory :=
  (List.range p).foldl (fun mem lane =>
    (mem.set (lane * (4*s)) (initialBlock h0 0 lane)).set
      (lane * (4*s) + 1) (initialBlock h0 1 lane))
    (List.replicate (p * (4*s)) zero)

def addressBlock (pass lane slice blocks passes counter : Nat) : Block :=
  let input : Block := [BitVec.ofNat 64 pass, BitVec.ofNat 64 lane, BitVec.ofNat 64 slice,
    BitVec.ofNat 64 blocks, BitVec.ofNat 64 passes, 2, BitVec.ofNat 64 counter] ++ List.replicate 121 0
  compress zero (compress zero input)

def referenceLane (j2 pass slice lane p : Nat) : Nat :=
  if pass = 0 ∧ slice = 0 then lane else j2 % p

/-- The start of the ordered reference window in §3.4.2. -/
def windowStart (pass slice s : Nat) : Nat :=
  if pass = 0 then 0 else (((slice+1) % 4) * s)

/-- The size of W after omitting the preceding block for the same lane
    or the last index at the start of a segment for a different lane. -/
def windowSize (pass slice i s : Nat) (same : Bool) : Nat :=
  let completed := (if pass = 0 then slice else 3) * s
  if same then completed + i - 1 else completed - (if i = 0 then 1 else 0)

def referenceColumn (j1 pass slice i s : Nat) (same : Bool) : Nat :=
  let w := windowSize pass slice i s same
  let x := j1*j1 / 2^32
  let y := w*x / 2^32
  (windowStart pass slice s + (w-1-y)) % (4*s)

def firstBlock (pass slice : Nat) : Nat := if pass = 0 ∧ slice = 0 then 2 else 0

def predecessor (column laneLen : Nat) : Nat :=
  if column = 0 then laneLen-1 else column-1

/-- One write in the slicewise algorithm of §3.2.
    Address block counters start at 1, with a partial final address block
    supplying words whenever the segment length is not divisible by 128. -/
def fillBlock (mem : Memory) (passes p s pass slice lane i : Nat) : Memory :=
  let laneLen := 4*s
  let column := slice*s+i
  let prev := mem[lane*laneLen + predecessor column laneLen]!
  let j := if pass = 0 ∧ slice < 2 then
    (addressBlock pass lane slice (p*laneLen) passes (1+i/128))[i % 128]!
    else prev[0]!
  let refLane := referenceLane (j.toNat / 2^32) pass slice lane p
  let refColumn := referenceColumn (j.toNat % 2^32) pass slice i s (refLane == lane)
  let g := compress prev mem[refLane*laneLen+refColumn]!
  let current := lane*laneLen+column
  mem.set current (if pass = 0 then g else xorBlock g mem[current]!)

def fillSegment (mem : Memory) (passes p s pass slice lane : Nat) : Memory :=
  let first := firstBlock pass slice
  (List.range' first (s-first)).foldl (fun a i => fillBlock a passes p s pass slice lane i) mem

def fillSlice (mem : Memory) (passes p s pass slice : Nat) : Memory :=
  (List.range p).foldl (fun a lane => fillSegment a passes p s pass slice lane) mem

def fillPass (mem : Memory) (passes p s pass : Nat) : Memory :=
  (List.range 4).foldl (fun a slice => fillSlice a passes p s pass slice) mem

def fill (mem : Memory) (passes p s : Nat) : Memory :=
  (List.range passes).foldl (fun a pass => fillPass a passes p s pass) mem

def finalBlock (mem : Memory) (p laneLen : Nat) : Block :=
  (List.range p).foldl (fun a lane => xorBlock a mem[(lane+1)*laneLen-1]!) zero

def finalize (mem : Memory) (p laneLen n : Nat) : Bytes :=
  hashLong (RFC7693.bytes (finalBlock mem p laneLen) 1024) n

def valid (password salt secret ad : Bytes) (t m p n : Nat) : Prop :=
  0 < p ∧ p < 2^24 ∧ 8*p ≤ m ∧ m < 2^32 ∧ 0 < t ∧ t < 2^32 ∧
  4 ≤ n ∧ n < 2^32 ∧ password.length < 2^32 ∧ salt.length < 2^32 ∧
  secret.length < 2^32 ∧ ad.length < 2^32

def output (password salt secret ad : Bytes) (t m p n : Nat) : Bytes :=
  let s := m / (4*p)
  let h0 := initialHash password salt secret ad t m p n
  finalize (fill (initializeMemory h0 p s) t p s) p (4*s) n

end RFC9106
