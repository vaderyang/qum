import QumProofs.Fips205
import QumProofs.VectorIO

open VectorIO

private def params : String → IO Fips205.ParameterSet
  | "128s" => pure .shake128s
  | "128f" => pure .shake128f
  | "192s" => pure .shake192s
  | "192f" => pure .shake192f
  | "256s" => pure .shake256s
  | "256f" => pure .shake256f
  | x => throw (IO.userError s!"unknown SLH-DSA parameter set {x}")

private def bytes (s : String) : IO Bytes :=
  if s = "-" then pure [] else hex s

private def rand (s : String) (n : Nat) : IO (Option Bytes) :=
  if s = "-" then pure none else some <$> bytesOfSize s n

private def verdict (actual : Bool) (expected : String) : IO Unit := do
  unless (expected == "0" || expected == "1") && actual == (expected == "1") do
    throw (IO.userError s!"expected verdict {expected}, got {actual}")

private def check : List String → IO Nat
  | ["keygen", p, _, seed, pk, sk] => do
    let set ← params p
    let n := set.params.n
    let seed ← bytesOfSize seed (3*n)
    let (actualPk, actualSk) ← required "keygen" (Fips205.keygenInternal set (seed.take n)
      (Fips205.chunk seed n n) (seed.drop (2*n)))
    checkBytes "public key" actualPk (← hex pk)
    checkBytes "private key" actualSk (← hex sk)
    return 0
  | ["sign-internal", p, _, rnd, sk, pk, msg, sig] => do
    let set ← params p
    let (sk, pk, msg) ← (·, ·, ·) <$> hex sk <*> hex pk <*> bytes msg
    let actual ← required "sign-internal" (Fips205.signInternal set sk msg (← rand rnd set.params.n))
    checkBytes "signature" actual (← hex sig)
    verdict (Fips205.verifyInternal set pk msg actual) "1"
    return 1
  | ["sign-pure", p, _, rnd, sk, pk, ctx, msg, sig] => do
    let set ← params p
    let (sk, pk, ctx, msg) ← (·, ·, ·, ·) <$> hex sk <*> hex pk <*> bytes ctx <*> bytes msg
    let actual ← required "sign-pure" (Fips205.sign set sk msg ctx (← rand rnd set.params.n))
    checkBytes "signature" actual (← hex sig)
    verdict (Fips205.verify set pk msg ctx actual) "1"
    return 2
  | ["verify-internal", p, _, expected, pk, msg, sig] => do
    verdict (Fips205.verifyInternal (← params p) (← hex pk) (← bytes msg) (← hex sig)) expected
    return 3
  | ["verify-pure", p, _, expected, pk, ctx, msg, sig] => do
    verdict (Fips205.verify (← params p) (← hex pk) (← bytes msg) (← bytes ctx) (← hex sig)) expected
    return 4
  | _ => throw (IO.userError "invalid SLH-DSA vector record")

private def checkV3Keys : IO Unit := do
  let vectors ← IO.FS.lines "../../tests/data/v3/signing-keys.txt"
  let rows := vectors.toList.drop 1
  unless rows.length == 4 do throw (IO.userError "expected four v3 signing key vectors")
  let profiles := [(259, Fips205.ParameterSet.shake128s, 0), (260, .shake192s, 0),
    (261, .shake256s, 0), (262, .shake256s, 32)]
  for (line, (id, set, mlSeedLen)) in rows.zip profiles do
    let ["key", idText, seedText, _, qpkText, _] := line.splitOn " "
      | throw (IO.userError "invalid v3 signing key vector")
    unless idText.toNat? == some id do throw (IO.userError "wrong v3 signing key vector ID")
    let n := set.params.n
    let seed := (← bytesOfSize seedText (mlSeedLen + 3*n)).drop mlSeedLen
    let (pk,_) ← required "v3 SLH key generation" (Fips205.keygenInternal set
      (seed.take n) (Fips205.chunk seed n n) (seed.drop (2*n)))
    let raw := (← hex qpkText).drop 8
    checkBytes "v3 SLH public key" pk (raw.drop (if mlSeedLen == 0 then 0 else 2592))
  IO.println "FIPS 205: all four v3 SLH-DSA component keys passed"

def main : IO Unit := do
  let file : System.FilePath := "../../tests/data/acvp_slhdsa.txt"
  let rows ← IO.FS.lines file
  let mut counts := #[0, 0, 0, 0, 0]
  for i in [:rows.size] do
    let fields := rows[i]!.splitOn " "
    try
      let category ← check fields
      counts := counts.modify category (· + 1)
    catch e =>
      throw (IO.userError s!"{file}:{i+1} ({fields[0]!}, SHAKE-{fields[1]!}, tcId={fields[2]!}): {e}")
  unless counts == #[6, 3, 3, 2, 4] do
    throw (IO.userError s!"unexpected SLH-DSA vector counts {counts}")
  IO.println s!"FIPS 205: all {rows.size} SLH-DSA-SHAKE ACVP cases passed"
  checkV3Keys
