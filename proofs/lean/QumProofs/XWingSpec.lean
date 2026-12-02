/-
  X-Wing (draft-connolly-cfrg-xwing-kem-11, §5) on top of ML-KEM-768
  (`KemSpec.lean`), and the public ML-KEM algorithms of FIPS 203 §7.

  As for ML-KEM, the primitives are parameters: `XPrims` adds X25519 (RFC 7748)
  and the 96-byte SHAKE256 key expansion; SHA3-256 is `Prims.H`. Byte strings
  are lists of byte values.
-/
import QumProofs.KemSpec

namespace Spec

/-- The functions X-Wing adds to those of ML-KEM. -/
structure XPrims where
  /-- SHAKE256(sk, 8·96) (§5.2). -/
  SHAKE96 : List Nat → List Nat
  /-- X25519(k, u) (RFC 7748 §5), 32 bytes. -/
  X25519 : List Nat → List Nat → List Nat

/-- X25519_BASE: the u-coordinate 9, little-endian. -/
def x25519Base : List Nat := 9 :: List.replicate 31 0

/-- XWingLabel = `\./` `/^\` (§5.3). -/
def xwingLabel : List Nat := [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]

/-- expandDecapsulationKey(sk) (§5.2): (sk_M, sk_X, pk_M, pk_X). -/
def expandKey (P : Prims) (X : XPrims) (sk : List Nat) :
    List Nat × List Nat × List Nat × List Nat :=
  let e := X.SHAKE96 sk
  let (pkM, skM) := keyGenInternal P (chunk e 0 32) (chunk e 32 32)
  let skX := chunk e 64 32
  let pkX := X.X25519 skX x25519Base
  (skM, skX, pkM, pkX)

/-- The public key of sk (GenerateKeyPairDerand, §5.2): pk_M ‖ pk_X. -/
def publicKey (P : Prims) (X : XPrims) (sk : List Nat) : List Nat :=
  let (_, _, pkM, pkX) := expandKey P X sk
  pkM ++ pkX

/-- Combiner (§5.3): SHA3-256(ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel). -/
def combiner (P : Prims) (ssM ssX ctX pkX : List Nat) : List Nat :=
  P.H (ssM ++ ssX ++ ctX ++ pkX ++ xwingLabel)

/-- EncapsulateDerand(pk, eseed) (§5.4.1). `none` if ML-KEM's input check on
    pk_M fails. Returns (ss, ct). -/
def encapsulateDerand (P : Prims) (X : XPrims) (pk eseed : List Nat) :
    Option (List Nat × List Nat) :=
  let pkM := chunk pk 0 1184
  let pkX := chunk pk 1184 32
  let ekX := chunk eseed 32 32
  let ctX := X.X25519 ekX x25519Base
  let ssX := X.X25519 ekX pkX
  match encapsInternal P pkM (chunk eseed 0 32) with
  | none => none
  | some (ssM, ctM) => some (combiner P ssM ssX ctX pkX, ctM ++ ctX)

/-- Decapsulate(sk, ct) (§5.5). `none` if ML-KEM's input check on sk_M fails
    (it cannot for an expanded key). -/
def decapsulate (P : Prims) (X : XPrims) (sk ct : List Nat) : Option (List Nat) :=
  let (skM, skX, _, pkX) := expandKey P X sk
  let ctM := chunk ct 0 1088
  let ctX := chunk ct 1088 32
  match decapsInternal P skM ctM with
  | none => none
  | some ssM => some (combiner P ssM (X.X25519 skX ctX) ctX pkX)

end Spec
