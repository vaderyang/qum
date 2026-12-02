import QumProofs.Fips202

/-! Salted FrodoKEM-1344-SHAKE from draft-longa-cfrg-frodokem-03 §§6–7
    and Tables 1–5. The ISO/IEC 18033-2:2006/Amd 2:2026 Clause 14 text
    remains to be checked against this transcription. -/
namespace FrodoSpec

abbrev Bytes := List Nat
abbrev Matrix := Array (Array Nat)

def n : Nat := 1344
def width : Nat := 8
def q : Nat := 65536
def c1Len : Nat := 2 * width * n
def c2End : Nat := c1Len + 2 * width * width
def pkLen : Nat := 16 + c1Len
def skLen : Nat := 32 + pkLen + c1Len + 32
def ctLen : Nat := c2End + 64

/-- §6.1 and §6.4 coincide on the bytes of a word, with opposite orders. -/
def wordLE (low high : Nat) : Nat := low + 256 * high

def wordBytes (little : Bool) (value : Nat) : List Nat :=
  let low := value % 256
  let high := value / 256
  if little then [low, high] else [high, low]

def wordAt (little : Bool) (bytes : Array Nat) (i : Nat) : Nat :=
  if little then wordLE bytes[2*i]! bytes[2*i+1]!
  else wordLE bytes[2*i+1]! bytes[2*i]!

def matrix (rows cols : Nat) (f : Nat → Nat → Nat) : Matrix :=
  Array.ofFn (n := rows) fun i => Array.ofFn (n := cols) fun j => f i.val j.val

def transpose (rows cols : Nat) (a : Matrix) : Matrix :=
  matrix cols rows fun i j => a[j]![i]!

def pack (little : Bool) (a : Matrix) : Bytes :=
  a.toList.flatMap fun row => row.toList.flatMap (wordBytes little)

/-- With `D = 16` each pair of bytes is a canonical ring representative.
    In an expanded key the same bits in little-endian order represent signed
    two's-complement coefficients, interpreted in ℤ/2¹⁶ℤ. -/
def unpack (little : Bool) (rows cols : Nat) (bytes : Bytes) : Matrix :=
  let bytes := bytes.toArray
  matrix rows cols fun i j => wordAt little bytes (i*cols + j)

def thresholds : List Nat := [9142, 23462, 30338, 32361, 32725, 32765]

def magnitude (t : Nat) : Nat := (thresholds.filter (fun threshold => threshold < t)).length

def signed (magnitude sign : Nat) : Nat :=
  if sign = 0 then magnitude else (q - magnitude) % q

def sample (word : Nat) : Nat := signed (magnitude (word / 2)) (word % 2)

def sampleMatrix (random : Array Nat) (start rows cols : Nat) : Matrix :=
  matrix rows cols fun i j => sample (wordAt true random (start + i*cols + j))

def aRowBytes (seedA : Bytes) (i : Nat) : Bytes :=
  Fips202.shake128 (wordBytes true i ++ seedA) (2*n)

def aRow (seedA : Bytes) (i : Nat) : Array Nat :=
  let bytes := (aRowBytes seedA i).toArray
  Array.ofFn (n := n) fun j => wordAt true bytes j.val

def gen (seedA : Bytes) : Matrix := Array.ofFn (n := n) fun i => aRow seedA i.val

/-- The unreduced sum of the first `k` coefficient products. -/
def dotPrefix (a b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => dotPrefix a b k + a k * b k

def dot (a b : Array Nat) : Nat := dotPrefix (fun i => a[i]!) (fun i => b[i]!) n

def mulAdd (rows cols : Nat) (a b : Matrix) (e : Matrix) : Matrix :=
  let bt := transpose n cols b
  matrix rows cols fun i j => (dot a[i]! bt[j]! + e[i]![j]!) % q

def encodeNibble (value : Nat) : Nat := (value % 16) * 4096

def decodeNibble (value : Nat) : Nat := ((value + 2048) / 4096) % 16

def encode (u : Bytes) : Matrix :=
  let bytes := u.toArray
  matrix width width fun i j =>
    let byte := bytes[(i*width+j)/2]!
    encodeNibble (if j % 2 = 0 then byte else byte / 16)

def decode (a : Matrix) : Bytes :=
  (List.range 32).map fun i =>
    let row := a[i / 4]!
    decodeNibble row[2*(i%4)]! + 16 * decodeNibble row[2*(i%4)+1]!

def keygen (seed : Bytes) : Bytes × Bytes :=
  let s := seed.take 32
  let seedSE := (seed.drop 32).take 64
  let z := seed.drop 96
  let seedA := Fips202.shake256 z 16
  let random := (Fips202.shake256 (0x5f :: seedSE) (4*n*width)).toArray
  let st := sampleMatrix random 0 width n
  let e := sampleMatrix random (width*n) n width
  let b := mulAdd n width (gen seedA) (transpose width n st) e
  let pk := seedA ++ pack false b
  (pk, s ++ pk ++ pack true st ++ Fips202.shake256 pk 32)

/-- §7.2 steps after obtaining the public key hash and explicit coins. -/
def reencrypt (pk pkh u salt : Bytes) : Matrix × Matrix × Bytes :=
  let g := Fips202.shake256 (pkh ++ u ++ salt) 96
  let random := (Fips202.shake256 (0x96 :: g.take 64) (4*n*width + 2*width*width)).toArray
  let sp := sampleMatrix random 0 width n
  let ep := sampleMatrix random (width*n) width n
  let epp := sampleMatrix random (2*width*n) width width
  let bp := mulAdd width n sp (gen (pk.take 16)) ep
  let v := mulAdd width width sp (unpack false n width (pk.drop 16)) epp
  let code := encode u
  let c := matrix width width fun i j => (v[i]![j]! + code[i]![j]!) % q
  (bp, c, g.drop 64)

def encaps (pk coins : Bytes) : Bytes × Bytes :=
  let u := coins.take 32
  let salt := coins.drop 32
  let (bp, c, k) := reencrypt pk (Fips202.shake256 pk 32) u salt
  let ct := pack false bp ++ pack false c ++ salt
  (ct, Fips202.shake256 (ct ++ k) 32)

def decaps (sk ct : Bytes) : Bytes :=
  let s := sk.take 32
  let pk := (sk.drop 32).take pkLen
  let st := unpack true width n ((sk.drop (32+pkLen)).take c1Len)
  let pkh := sk.drop (32+pkLen+c1Len)
  let bp := unpack false width n (ct.take c1Len)
  let c := unpack false width width ((ct.drop c1Len).take (c2End-c1Len))
  let salt := ct.drop c2End
  let m := matrix width width fun i j => (c[i]![j]! + q - dot bp[i]! st[j]! % q) % q
  let u := decode m
  let (bpp, cp, k) := reencrypt pk pkh u salt
  let selected := if bp == bpp && c == cp then k else s
  Fips202.shake256 (ct ++ selected) 32

end FrodoSpec
