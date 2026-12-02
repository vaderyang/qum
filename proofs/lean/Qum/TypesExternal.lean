-- Hand-written (not generated): Lean models of the external types reachable
-- from the translated code. The signatures must match
-- `TypesExternal_Template.lean` as produced by `extract.sh`.
--
-- * `std::io::Error` is an opaque type. The streaming driver passes the
--   device's original error through as the payload of `Error::Io`.
-- * `Zeroizing<Z>` is a wrapper that wipes its contents on drop; its value is
--   the wrapped `Z`.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-- [core::io::error::Error] -/
opaque core.io.error.Error : Type

/-- [zeroize::Zeroizing] -/
def zeroize.Zeroizing (Z : Type _) : Type _ := Z
