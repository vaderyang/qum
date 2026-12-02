/-! Reading the repository's space-separated, hex-encoded known-answer files. -/
namespace VectorIO

abbrev Bytes := List Nat

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def hex (s : String) : IO Bytes := go s.toList []
where
  go : List Char → Bytes → IO Bytes
    | [], acc => pure acc.reverse
    | a :: b :: rest, acc => do
      let some hi := nibble a | throw (IO.userError s!"invalid hex digit {a}")
      let some lo := nibble b | throw (IO.userError s!"invalid hex digit {b}")
      go rest ((16*hi + lo) :: acc)
    | [_], _ => throw (IO.userError "odd hex length")

def bytesOfSize (s : String) (n : Nat) : IO Bytes := do
  let b ← hex s
  unless b.length == n do throw (IO.userError s!"expected {n} bytes, read {b.length}")
  return b

def checkBytes (field : String) (actual expected : Bytes) : IO Unit := do
  if actual.length != expected.length then
    throw (IO.userError s!"{field}: expected {expected.length} bytes, got {actual.length}")
  for ((got, want), i) in (actual.zip expected).zipIdx do
    if got != want then throw (IO.userError s!"{field}[{i}]: expected {want}, got {got}")

def required (field : String) (result : Option α) : IO α :=
  match result with
  | some x => pure x
  | none => throw (IO.userError s!"{field}: key rejected")

/-- A malformed record or a failed comparison carries its source line. -/
def forRows (file : System.FilePath) (check : List String → IO Unit) : IO Nat := do
  let rows ← IO.FS.lines file
  for i in [:rows.size] do
    try check (rows[i]!.splitOn " ")
    catch e => throw (IO.userError s!"{file}:{i+1}: {e}")
  return rows.size

end VectorIO
