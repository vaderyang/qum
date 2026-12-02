import QumProofs.KeySpec
import QumProofs.Hmac

open Aeneas Aeneas.Std Result

namespace qum.keys.wire

def protectionValue (p : Protection) : QumV3.Protection :=
  ⟨p.memory_kib.val, p.passes.val, p.lanes.val⟩

/-- All three hard bounds and the exact four-block-per-lane divisibility check. -/
theorem protection_spec (p : Protection) :
    p.valid ⦃ b => b = (protectionValue p).valid ⦄ := by
  unfold Protection.valid protectionValue QumV3.Protection.valid
  simp only [UScalar.le_equiv, show (65536#u32).val = 65536 by rfl,
    show (262144#u32).val = 262144 by rfl, show (3#u32).val = 3 by rfl,
    show (6#u32).val = 6 by rfl, show (1#u32).val = 1 by rfl, show (4#u32).val = 4 by rfl]
  split <;> rename_i hm
  · split <;> rename_i hM
    · split <;> rename_i ht
      · split <;> rename_i hT
        · split <;> rename_i hl
          · split <;> rename_i hL
            · step as ⟨v,hv⟩
              simp [core.num.U32.is_multiple_of, UScalar.is_multiple_of, *]; rfl
            · simp [*]
          · simp [*]
        · simp [*]
      · simp [*]
    · simp [*]
  · simp [*]

/-- If framing or protection parameters reject, the translated driver returns before calling the KDF. -/
theorem unlock_rejects_before_kdf {D : Type} (d : Derive D) (initial : D) (file password : Slice U8)
    (e : Error) (h : secret_parameters file = ok (.Err e)) :
    SecretKey.unlock_using d initial file password = ok (.Err e,initial) := by
  simp [SecretKey.unlock_using, h]

theorem unlock_password_rejects_before_kdf {D : Type} (d : Derive D) (initial : D)
    (file password : Slice U8) (alg : Algorithm) (params : Protection)
    (h : secret_parameters file = ok (.Ok (alg, params))) (hp : valid_passphrase password = ok false) :
    SecretKey.unlock_using d initial file password = ok (.Err .InvalidKey,initial) := by
  simp [SecretKey.unlock_using, h, hp]

theorem fingerprint_spec (encoded : Slice U8) :
    fingerprint encoded ⦃ fp => abytes fp = Fips202.sha3_512
        (QumV3.domain "QUM public key fingerprint v1" ++ bvals encoded) ⦄ := by
  unfold fingerprint
  step with keccak.sha3_init_spec as ⟨s,hs⟩
  step with keccak.sha3_update_spec s [] hs FP_LABEL as ⟨t,ht⟩
  step with keccak.sha3_update_spec t _ ht encoded as ⟨u,hu⟩
  step with keccak.sha3_finish_spec u _ hu as ⟨fp,hf⟩
  have label : bvals FP_LABEL = QumV3.domain "QUM public key fingerprint v1" := by
    simp [FP_LABEL, bvals, QumV3.domain, Array.to_slice]
  simpa only [List.nil_append, label] using hf

end qum.keys.wire
