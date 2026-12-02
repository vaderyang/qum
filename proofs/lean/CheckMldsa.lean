import QumProofs.Fips204
import QumProofs.VectorIO

open VectorIO

private def params : String → IO Fips204.ParameterSet
  | "44" => pure .mlDsa44
  | "65" => pure .mlDsa65
  | "87" => pure .mlDsa87
  | x => throw (IO.userError s!"unknown parameter set {x}")

private def bytes (s : String) : IO VectorIO.Bytes :=
  if s = "-" then pure [] else hex s

private def checkVerdict (actual : Bool) (expected : String) : IO Unit := do
  unless expected == "0" || expected == "1" do
    throw (IO.userError s!"invalid verdict {expected}")
  unless actual == (expected == "1") do
    throw (IO.userError s!"expected verdict {expected}, got {actual}")

private def check : List String → IO Nat
  | ["keygen", p, _, seed, pk, sk] => do
    let set ← params p
    let xi ← bytesOfSize seed 32
    let (actualPk, actualSk) ← required "keygen" (Fips204.keyGenInternal set xi)
    checkBytes "pk" actualPk (← hex pk)
    checkBytes "sk" actualSk (← hex sk)
    return 0
  | ["sign-internal", p, _, rnd, sk, message, pk, sig] => do
    let (set, sk, msg, pk) ← (·, ·, ·, ·) <$> params p <*> hex sk <*> bytes message <*> hex pk
    let randomness ← bytesOfSize rnd 32
    let actual ← required "sign-internal" (Fips204.signInternal set sk msg randomness)
    checkBytes "signature" actual (← hex sig)
    checkVerdict (Fips204.verifyInternal set pk msg actual) "1"
    return 1
  | ["sign-pure", p, _, rnd, sk, ctx, message, pk, sig] => do
    let set ← params p
    let (sk, ctx, msg, pk) ← (·, ·, ·, ·) <$> hex sk <*> bytes ctx <*> bytes message <*> hex pk
    let randomness ← bytesOfSize rnd 32
    let actual ← required "sign-pure" (Fips204.sign set sk msg ctx randomness)
    checkBytes "signature" actual (← hex sig)
    checkVerdict (Fips204.verify set pk msg ctx actual) "1"
    return 2
  | ["verify-internal", p, _, expected, pk, message, sig] => do
    checkVerdict (Fips204.verifyInternal (← params p) (← hex pk) (← bytes message) (← hex sig)) expected
    return 3
  | ["verify-pure", p, _, expected, pk, ctx, message, sig] => do
    checkVerdict (Fips204.verify (← params p) (← hex pk) (← bytes message) (← bytes ctx) (← hex sig)) expected
    return 4
  | _ => throw (IO.userError "invalid ML-DSA vector record")

def main : IO Unit := do
  let file : System.FilePath := "../../tests/data/acvp_mldsa.txt"
  let rows ← IO.FS.lines file
  let mut counts := #[0, 0, 0, 0, 0]
  for i in [:rows.size] do
    let fields := rows[i]!.splitOn " "
    try
      let category ← check fields
      counts := counts.modify category (· + 1)
    catch e =>
      throw (IO.userError s!"{file}:{i+1} ({fields[0]!}, ML-DSA-{fields[1]!}, tcId={fields[2]!}): {e}")
  unless counts == #[6, 6, 6, 15, 6] do
    throw (IO.userError s!"unexpected ML-DSA vector counts {counts}")
  IO.println s!"FIPS 204: all {rows.size} ML-DSA-44/65/87 ACVP cases passed"
