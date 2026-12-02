/-
  The QUM file format (src/stream.rs, src/format.rs):

    "QUM\x02" ‖ X-Wing ciphertext (1120 B) ‖ chunk_0 ‖ … ‖ chunk_n
    chunk_i = Seal(key, nonce_i, aad = SHA3-256(header), plaintext_i)
    key     = SHA3-256("QUM-v1 payload key" ‖ X-Wing shared secret)
    nonce_i = 0x000000 ‖ u64_be(i) ‖ last_flag

  Every chunk but the last carries exactly 64 KiB of plaintext; the last
  carries fewer (possibly zero) and has last_flag = 1.

  The AEAD (ChaCha20-Poly1305, RFC 8439) is a parameter, as the other
  primitives are. Byte strings are lists of byte values.
-/
import QumProofs.XWingSpec

namespace Spec

/-- An AEAD: Seal(key, nonce, aad, msg) and Open(key, nonce, aad, ct). -/
structure AeadPrims where
  Seal : List Nat → List Nat → List Nat → List Nat → List Nat
  Open : List Nat → List Nat → List Nat → List Nat → Option (List Nat)

def magic : List Nat := [0x51, 0x55, 0x4d, 0x02]
def chunkLen : Nat := 65536
def tagLen : Nat := 16
def headerLen : Nat := 1124

/-- "QUM-v1 payload key". -/
def keyLabel : List Nat := "QUM-v1 payload key".toList.map Char.toNat

/-- key = SHA3-256("QUM-v1 payload key" ‖ ss). -/
def payloadKey (P : Prims) (ss : List Nat) : List Nat := P.H (keyLabel ++ ss)

/-- The 8-byte big-endian encoding of i mod 2⁶⁴. -/
def be64 (i : Nat) : List Nat := (List.range 8).map fun k => i / 256 ^ (7 - k) % 256

/-- nonce_i = 0x000000 ‖ u64_be(i) ‖ last_flag. -/
def nonce (i : Nat) (last : Bool) : List Nat := [0, 0, 0] ++ be64 i ++ [if last then 1 else 0]

/-- The payload for plaintext `pt`, starting at chunk number `i`. -/
def sealChunks (A : AeadPrims) (key aad : List Nat) (i : Nat) (pt : List Nat) : List Nat :=
  if pt.length < chunkLen then A.Seal key (nonce i true) aad pt
  else A.Seal key (nonce i false) aad (pt.take chunkLen) ++
    sealChunks A key aad (i + 1) (pt.drop chunkLen)
termination_by pt.length
decreasing_by simp only [List.length_drop, chunkLen] at *; omega

/-- Opens a payload starting at chunk number `i`: every chunk must authenticate,
    every chunk but the last must be full, and the last must be shorter. -/
def openChunks (A : AeadPrims) (key aad : List Nat) (i : Nat) (ct : List Nat) : Option (List Nat) :=
  if ct.length < tagLen then none
  else if ct.length < chunkLen + tagLen then A.Open key (nonce i true) aad ct
  else match A.Open key (nonce i false) aad (ct.take (chunkLen + tagLen)) with
    | none => none
    | some p => (openChunks A key aad (i + 1) (ct.drop (chunkLen + tagLen))).map (p ++ ·)
termination_by ct.length
decreasing_by simp only [List.length_drop, chunkLen, tagLen] at *; omega

/-- Why decryption fails. -/
inductive FileError where
  /-- Not a QUM file (too short for the header, or wrong magic). -/
  | format
  /-- X-Wing rejects the key or ciphertext. -/
  | invalidKey
  /-- A chunk does not authenticate, or the payload is truncated or extended. -/
  | decryption
  deriving DecidableEq

/-- Encryption of `pt` for `pk` with X-Wing randomness `eseed`. -/
noncomputable def encryptFile (P : Prims) (X : XPrims) (A : AeadPrims) (pk eseed pt : List Nat) :
    Except FileError (List Nat) :=
  match encapsulateDerand P X pk eseed with
  | none => .error .invalidKey
  | some (ss, enc) =>
    let header := magic ++ enc
    .ok (header ++ sealChunks A (payloadKey P ss) (P.H header) 0 pt)

/-- Decryption of `data` with the X-Wing secret key (seed) `sk`. -/
noncomputable def decryptFile (P : Prims) (X : XPrims) (A : AeadPrims) (sk data : List Nat) :
    Except FileError (List Nat) := by
  classical
  exact
    if data.length < headerLen ∨ data.take 4 ≠ magic then .error .format else
    match decapsulate P X sk (chunk data 4 1120) with
    | none => .error .invalidKey
    | some ss =>
      match openChunks A (payloadKey P ss) (P.H (data.take headerLen)) 0 (data.drop headerLen) with
      | none => .error .decryption
      | some pt => .ok pt

end Spec
