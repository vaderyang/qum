import QumProofs.ExecPrims
import QumProofs.VectorIO

/-! Execute the same spec definitions that occur in the Rust refinement theorems.
    Run with `lake env lean --run CheckKem.lean` from proofs/lean. -/
open Spec Spec.Exec VectorIO

private def checkFlag (kind flag : String) (accepted : Bool) : IO Unit := do
  unless flag == "0" || flag == "1" do throw (IO.userError s!"{kind}: invalid flag {flag}")
  unless accepted == (flag == "1") do
    throw (IO.userError s!"{kind}: expected validity {flag}, got {accepted}")

private def checkAcvp (p : ParameterSet) : List String → IO Unit
  | ["keygen", d, z, ek, dk] => do
    let (gotEk, gotDk) := keyGenInternalFor p prims (← bytesOfSize d 32) (← bytesOfSize z 32)
    checkBytes "keygen ek" gotEk (← bytesOfSize ek p.ekLen)
    checkBytes "keygen dk" gotDk (← bytesOfSize dk p.dkLen)
  | ["encap", ek, dk, m, c, k] => do
    let (key, ct) ← required "encap"
      (encapsInternalFor p prims (← bytesOfSize ek p.ekLen) (← bytesOfSize m 32))
    checkBytes "encap ciphertext" ct (← bytesOfSize c p.ctLen)
    checkBytes "encap shared secret" key (← bytesOfSize k 32)
    checkBytes "encap decapsulation"
      (← required "decaps" (decapsInternalFor p prims (← bytesOfSize dk p.dkLen) ct)) key
  | ["decap", dk, c, k] => do
    let key ← required "decap" (decapsInternalFor p prims (← bytesOfSize dk p.dkLen) (← bytesOfSize c p.ctLen))
    checkBytes "decap shared secret" key (← bytesOfSize k 32)
  | ["ekcheck", s, flag] => do
    let ek ← hex s
    checkFlag "ekcheck" flag (ek.length == p.ekLen &&
      (encapsInternalFor p prims ek (List.replicate 32 0)).isSome)
  | ["dkcheck", s, flag] => do
    let dk ← hex s
    checkFlag "dkcheck" flag (dk.length == p.dkLen &&
      (decapsInternalFor p prims dk (List.replicate p.ctLen 0)).isSome)
  | _ => throw (IO.userError "unknown ACVP record or wrong field count")

private def checkXWing : List String → IO Unit
  | [s, pk, es, c, k] => do
    let seed ← bytesOfSize s 32
    let pub := publicKey prims xPrims seed
    checkBytes "X-Wing public key" pub (← bytesOfSize pk 1216)
    let (key, ct) ← required "X-Wing encaps" (encapsulateDerand prims xPrims pub (← bytesOfSize es 64))
    let wantCt ← bytesOfSize c 1120
    let wantKey ← bytesOfSize k 32
    checkBytes "X-Wing ciphertext" ct wantCt
    checkBytes "X-Wing shared secret" key wantKey
    checkBytes "X-Wing decapsulation"
      (← required "X-Wing decaps" (decapsulate prims xPrims seed wantCt)) wantKey
  | _ => throw (IO.userError "expected five X-Wing fields")

private def checkKat : List String → IO Unit
  | [seed, ekHash, dkHash, ctHash, k, reject] => do
    let h := fun (s : String) => prims.H ((s ++ seed).toUTF8.data.toList.map UInt8.toNat)
    let (ek, dk) := keyGenInternal prims (h "d") (h "z")
    checkBytes "KAT H(ek)" (prims.H ek) (← bytesOfSize ekHash 32)
    checkBytes "KAT H(dk)" (prims.H dk) (← bytesOfSize dkHash 32)
    let (key, ct) ← required "KAT encaps" (encapsInternal prims ek (h "m"))
    checkBytes "KAT H(ct)" (prims.H ct) (← bytesOfSize ctHash 32)
    checkBytes "KAT shared secret" key (← bytesOfSize k 32)
    checkBytes "KAT decapsulation" (← required "KAT decaps" (decapsInternal prims dk ct)) key
    let bad := ct.modify 0 (· ^^^ 1)
    checkBytes "KAT implicit rejection"
      (← required "KAT modified ciphertext" (decapsInternal prims dk bad)) (← bytesOfSize reject 32)
  | _ => throw (IO.userError "expected six ML-KEM KAT fields")

private def checkAcvpFile (dir : System.FilePath) (p : ParameterSet) (bits : Nat) : IO Unit := do
  let kinds := #["keygen", "encap", "decap", "ekcheck", "dkcheck"]
  let counts ← IO.mkRef (Array.replicate kinds.size 0)
  let _ ← forRows (dir / s!"acvp_mlkem{bits}.txt") fun row => do
    checkAcvp p row
    counts.modify fun a => a.modify (kinds.idxOf row.head!) (· + 1)
  let got ← counts.get
  unless got == #[25, 25, 10, 10, 10] do throw (IO.userError s!"ACVP ML-KEM-{bits} counts {got}")
  IO.println s!"ACVP ML-KEM-{bits} {kinds} {got} passed"

def main (args : List String) : IO Unit := do
  let dir : System.FilePath ← match args with
    | [] => pure "../../tests/data"
    | [dir] => pure dir
    | _ => throw (IO.userError "usage: CheckKem.lean [vector-directory]")
  checkAcvpFile dir .mlkem768 768
  checkAcvpFile dir .mlkem1024 1024
  let n ← forRows (dir / "xwing_draft11.txt") checkXWing
  unless n == 3 do throw (IO.userError s!"expected 3 X-Wing vectors, got {n}")
  let m ← forRows (dir / "mlkem_kat.txt") checkKat
  unless m == 3 do throw (IO.userError s!"expected 3 ML-KEM KATs, got {m}")
  IO.println s!"{n} X-Wing draft-11 vectors and {m} ML-KEM KATs passed"
