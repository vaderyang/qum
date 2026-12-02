import QumProofs.KeySpec
import QumProofs.Rfc9106
import QumProofs.Aead

namespace QumV3

/-- The exact suite-1 Argon2id invocation at the key-file boundary. -/
def unlockingKey (password salt : Bytes) (p : Protection) : Bytes :=
  (RFC9106.output (password.map (BitVec.ofNat 8)) (salt.map (BitVec.ofNat 8)) [] [] p.passes p.memory p.lanes 32).map BitVec.toNat

def protectedSeed (alg : KeyAlgorithm) (p : Protection) (salt nonce password seed : Bytes) : Locked :=
  let skeleton : Locked := ⟨alg,p,salt,nonce,[]⟩
  let key := unlockingKey password salt p
  {skeleton with wrapped := RFC8439.sealAEAD key nonce (domain "QUM secret key v1" ++ skeleton.header) seed}

/-- Every admitted seed, salt, nonce and password round-trips through the actual
    RFC 9106 key and RFC 8439 seal, serialized header, parser and authenticated open. -/
theorem unlock_protected_seed (alg : KeyAlgorithm) (p : Protection) (salt nonce password seed : Bytes)
    (hp : p.valid = true) (hs : salt.length = 16) (hn : nonce.length = 12)
    (hseed : seed.length = alg.seedLen) (hpass : 0 < password.length ∧ password.length ≤ 1024) :
    unlock unlockingKey RFC8439.openAEAD (protectedSeed alg p salt nonce password seed).encode password = some seed := by
  let file := protectedSeed alg p salt nonce password seed
  have hw : file.wrapped.length = file.alg.seedLen + 16 := by
    simp [file,protectedSeed,RFC8439.sealAEAD,hseed]
  have parsed : parseSecret file.encode = some file := parse_lockedFile file hp hs hn hw
  change unlock unlockingKey RFC8439.openAEAD file.encode password = _
  have ne : password.isEmpty = false := by
    cases password <;> simp_all
  unfold unlock
  simp only [parsed,Option.bind_eq_bind,Option.bind,ne,Bool.false_or,
    show ¬ password.length > 1024 by omega,decide_false,Bool.false_eq_true,ite_false]
  exact RFC8439.aeadCorrect.open_seal ..

end QumV3
