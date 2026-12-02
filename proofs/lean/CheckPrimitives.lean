import QumProofs.HmacSpec
import QumProofs.Fips202
import QumProofs.Rfc8439
import QumProofs.X25519
import QumProofs.Rfc9106
import QumProofs.VectorIO

open VectorIO

private def kdfBytes (s : String) : IO RFC7693.Bytes := do
  if s == "-" then return []
  return (← hex s).map (BitVec.ofNat 8)

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"invalid number {s}")
  return n

private def checkHmac : List String → IO Unit
  | [id, key, message, tag] => do
    let expected ← bytesOfSize tag (if id == "4" then 32 else 64)
    checkBytes s!"NIST HMAC-SHA3-512 #{id}"
      ((HmacSha3.mac (← hex key) (← hex message)).take expected.length) expected
  | _ => throw (IO.userError "invalid HMAC sample")

private def checkBlake2b : List String → IO Unit
  | [id, input, size, digest] => do
    let n ← number size
    let got := RFC7693.hash (← kdfBytes input) n
    checkBytes id (got.map BitVec.toNat) (← bytesOfSize digest n)
  | _ => throw (IO.userError "invalid BLAKE2b record")

private def checkArgon2id : List String → IO Unit
  | [id, t, m, p, n, password, salt, secret, ad, tag] => do
    let (passes, memory, lanes, size) ← pure (← number t, ← number m, ← number p, ← number n)
    let got := RFC9106.output (← kdfBytes password) (← kdfBytes salt)
      (← kdfBytes secret) (← kdfBytes ad) passes memory lanes size
    checkBytes id (got.map BitVec.toNat) (← bytesOfSize tag size)
  | _ => throw (IO.userError "invalid Argon2id record")

private def checkKdfIntermediates : IO Unit := do
  let b : RFC7693.Bytes := [97, 98, 99] ++ List.replicate 125 0
  let v := RFC7693.workVector (RFC7693.init 64).h 3 true
  let first := RFC7693.round (RFC7693.words b 16) v 0
  unless first == [0x86b7c1568029bb79, 0xc12cbcc809ff59f3, 0xc6a5214cc0eaca8e, 0x0c87cd524c14cc5d,
      0x44ee6039bd86a9f7, 0xa447c850aa694a7e, 0xde080f1bb1c0f84b, 0x595cb8a9a1aca66c,
      0xbec3ae837eac4887, 0x6267fc79df9d6ad1, 0xfa87b01273fa6dbe, 0x521a715c63e08d8a,
      0xe02d0975b8d37a83, 0x1c7b754f08b7d193, 0x8f885a76b6e578fe, 0x2318a24e2140fc64] do
    throw (IO.userError "RFC 7693 Appendix A: first round")
  let h0 := RFC9106.initialHash (List.replicate 32 1) (List.replicate 16 2)
    (List.replicate 8 3) (List.replicate 12 4) 3 32 4 32
  checkBytes "RFC 9106 §5.3 H0" (h0.map BitVec.toNat)
    (← hex ("2889de487eb42ae500c0007ed9252f1069eadec40d5765b485de6dc2437a67b8" ++
      "546a2f0acc1a0882db8fcf74714b472e94df421a5da1112ffa11434370a1e997"))
  let endpoints : List (List RFC7693.Word) :=
    [[0x6b2e09f10671bd43, 0xf69f5c27918a21be, 0xdea7810ea41290e1, 0x6787f7171870f893,
      0x377fa81666dc7f2b, 0x50e586398a9c39c8, 0x6f732732a550924a, 0x81f88b28683ea8e5],
     [0x3653ec9d01583df9, 0x69ef53a72d1e1fd3, 0x35635631744ab54f, 0x599512e96a37ab6e,
      0x4d4b435cea35caa6, 0xc582210d99ad1359, 0xd087971b36fd6d77, 0xa55222a93754c692],
     [0x942363968ce597a4, 0xa22448c0bdad5760, 0xa5f80662b6fa8748, 0xa0f9b9ce392f719f,
      0xd723359b485f509b, 0xcb78824f42375111, 0x35bc8cc6e83b1875, 0x0b012846a40f346a]]
  let mut memory := RFC9106.initializeMemory h0 4 2
  for pass in [:3] do
    memory := RFC9106.fillPass memory 3 4 2 pass
    unless memory[0]!.take 4 ++ memory[31]!.drop 124 == endpoints[pass]! do
      throw (IO.userError s!"RFC 9106 §5.3: block words after pass {pass}")

private def checkFips202 : List String → IO Unit
  | [alg, id, input, size, digest] => do
    let msg ← if input == "-" then pure [] else hex input
    let some n := size.toNat? | throw (IO.userError "invalid output length")
    let want ← bytesOfSize digest n
    let got ← match alg with
      | "SHA3_256" => pure (Fips202.sha3_256 msg)
      | "SHA3_512" => pure (Fips202.sha3_512 msg)
      | "SHAKE128" => pure (Fips202.shake128 msg n)
      | "SHAKE256" => pure (Fips202.shake256 msg n)
      | _ => throw (IO.userError s!"unknown primitive {alg}")
    checkBytes s!"{alg} {id}" got want
  | _ => throw (IO.userError "expected algorithm, vector ID, message, output length and digest")

private def check8439 : List String → IO Unit
  | ["block", id, k, n, ctr, want] => do
    checkBytes id (RFC8439.block (← bytesOfSize k 32) (← bytesOfSize n 12) (← counter ctr))
      (← bytesOfSize want 64)
  | ["crypt", id, k, n, ctr, m, want] => do
    checkBytes id (RFC8439.crypt (← bytesOfSize k 32) (← bytesOfSize n 12) (← counter ctr) (← hex m))
      (← hex want)
  | ["poly", id, k, m, want] => do
    checkBytes id (RFC8439.poly1305 (← bytesOfSize k 32) (← hex m)) (← bytesOfSize want 16)
  | ["otk", id, k, n, want] => do
    checkBytes id (RFC8439.otk (← bytesOfSize k 32) (← bytesOfSize n 12)) (← bytesOfSize want 32)
  | ["aead", id, key, nonce, aad, msg, ct, tag] => do
    let k ← bytesOfSize key 32
    let n ← bytesOfSize nonce 12
    let a ← hex aad
    let m ← hex msg
    let c ← hex ct
    let t ← bytesOfSize tag 16
    checkBytes id (RFC8439.sealAEAD k n a m) (c ++ t)
    checkBytes id (← required id (RFC8439.openAEAD k n a (c ++ t))) m
    unless (RFC8439.openAEAD k n a (c ++ t.set 0 (t[0]! ^^^ 1))).isNone do
      throw (IO.userError s!"{id}: accepted changed tag")
  | _ => throw (IO.userError "invalid RFC 8439 record")
where
  counter (s : String) : IO Nat := do
    let some c := s.toNat? | throw (IO.userError "invalid counter")
    return c

private def checkX25519 (runMillion : Bool) : IO Unit := do
  let x := RFC7748.x25519
  let base := 9 :: List.replicate 31 0
  checkBytes "RFC 7748 §5.2 case 1"
    (x (← hex "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
       (← hex "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"))
    (← hex "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552")
  checkBytes "RFC 7748 §5.2 case 2"
    (x (← hex "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d")
       (← hex "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"))
    (← hex "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957")
  let alice ← hex "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
  let bob ← hex "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
  let pkA ← hex "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
  let pkB ← hex "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
  let shared ← hex "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
  checkBytes "RFC 7748 §6.1 Alice public key" (x alice base) pkA
  checkBytes "RFC 7748 §6.1 Bob public key" (x bob base) pkB
  checkBytes "RFC 7748 §6.1 Alice shared secret" (x alice pkB) shared
  checkBytes "RFC 7748 §6.1 Bob shared secret" (x bob pkA) shared

  let mut k := base
  let mut u := base
  for i in [:if runMillion then 1000000 else 1000] do
    (k, u) := (x k u, k)
    match i+1 with
    | 1 => checkBytes "RFC 7748 §5.2 iteration 1" k
             (← hex "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079")
    | 1000 => checkBytes "RFC 7748 §5.2 iteration 1000" k
                (← hex "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51")
    | 1000000 => checkBytes "RFC 7748 §5.2 iteration 1000000" k
                   (← hex "7c3911e0ab2586fd864497297e575e6f3bc601c0883c30df5f4dd2d24f665424")
    | _ => pure ()

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--million"] do throw (IO.userError "usage: checkPrimitives [--million]")
  let n ← forRows "../../tests/data/fips202.txt" checkFips202
  unless n == 18 do throw (IO.userError s!"expected 18 NIST SHA-3/SHAKE vectors, got {n}")
  let h ← forRows "../../tests/data/hmac-sha3-512.txt" checkHmac
  unless h == 4 do throw (IO.userError s!"expected 4 NIST HMAC-SHA3-512 samples, got {h}")
  IO.println s!"{h} NIST HMAC-SHA3-512 samples passed"
  let c ← forRows "../../tests/data/rfc8439.txt" check8439
  unless c == 28 do throw (IO.userError s!"expected 28 RFC 8439 vectors, got {c}")
  let b ← forRows "../../tests/data/blake2b.txt" checkBlake2b
  unless b == 6 do throw (IO.userError s!"expected 6 BLAKE2b vectors, got {b}")
  let a ← forRows "../../tests/data/argon2id.txt" checkArgon2id
  unless a == 6 do throw (IO.userError s!"expected 6 Argon2id vectors, got {a}")
  checkKdfIntermediates
  checkX25519 (args == ["--million"])
  IO.println s!"{n} NIST SHA-3/SHAKE vectors, {c} RFC 8439 vectors and RFC 7748 X25519 checks passed"
  IO.println s!"{b} BLAKE2b and {a} Argon2id vectors and RFC intermediate checks passed"
