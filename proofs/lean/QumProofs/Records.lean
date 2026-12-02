import QumProofs.RecordSpec
import Qum.Funs
open Aeneas Aeneas.Std Result

namespace qum.v3

/-- The runtime framing check enforces the exact inclusive length and exclusive counter bounds. -/
theorem frame_spec (index len : U32) :
    frame index len ⦃ res => match res with
      | .Ok last => QumV3.frame index.val len.val = some last
      | .Err e => e = .Format ∧ QumV3.frame index.val len.val = none ⦄ := by
  have limit : LIMIT = ok 16777216#u32 := by unfold LIMIT; rfl
  unfold frame QumV3.frame QumV3.recordLimit
  simp only [limit,bind_ok,show 16777216#u32 - 1#u32 = ok 16777215#u32 by rfl]
  split_ifs <;> simp_all only [WP.spec_ok, true_and, and_true, Option.some.injEq]
    <;> scalar_tac

theorem publish_on_rejection {S : Type} (effects : Staging S) (e : Error) (initial : S) :
    publish effects (.Err e) initial =
      (do let stopped ← effects.abort initial; ok (.Err e, stopped)) := by
  simp [publish]

theorem publish_after_flush_error {S : Type} (effects : Staging S) (sender : Sender)
    (initial flushed : S) (e : Error) (h : effects.flush initial = ok (.Err e,flushed)) :
    publish effects (.Ok sender) initial =
      (do let stopped ← effects.abort flushed; ok (.Err e, stopped)) := by
  simp [publish,h]

theorem publish_after_success {S : Type} (effects : Staging S) (sender : Sender)
    (initial flushed published : S) (h : effects.flush initial = ok (.Ok (),flushed))
    (hc : effects.commit flushed = ok (.Ok (),published)) :
    publish effects (.Ok sender) initial = ok (.Ok sender,published) := by
  simp [publish,h,hc]

theorem publish_after_commit_error {S : Type} (effects : Staging S) (sender : Sender)
    (initial flushed partialOut : S) (e : Error) (h : effects.flush initial = ok (.Ok (),flushed))
    (hc : effects.commit flushed = ok (.Err e,partialOut)) :
    publish effects (.Ok sender) initial =
      (do let stopped ← effects.abort partialOut; ok (.Err e, stopped)) := by
  simp [publish,h,hc]

/-- Finite in-memory encryption executes the same extracted streaming driver with a slice and Vec. -/
theorem finite_seal (rs : Slice keys.wire.PublicKey) (signer : Option keys.wire.SecretKey)
    (coins : Coins) (pt : Slice U8) :
    encrypt_bytes_derand rs signer coins pt =
      (do let (r,_,out) ← encrypt_derand SliceInput.Insts.QumV3Input alloc.vec.VecU8.Insts.QumV3Output
              rs signer coins ⟨pt,0#usize⟩ (alloc.vec.Vec.new U8)
          match r with
          | .Ok _ => ok (.Ok out)
          | .Err e => ok (.Err e)) := by
  simp [encrypt_bytes_derand, SliceInput.new]
  congr 1

/-- Finite in-memory decryption exposes exactly the successful staged output of the streaming driver. -/
theorem finite_open (sk : keys.wire.SecretKey) (policy : envelope.Policy) (file : Slice U8) :
    decrypt_bytes sk policy file =
      (do let (r,_,out) ← decrypt_staged SliceInput.Insts.QumV3Input PrivateBuffer.Insts.QumV3Staging
              sk policy ⟨file,0#usize⟩ (alloc.vec.Vec.with_capacity U8 file.len)
          match r with
          | .Ok sender => ok (.Ok (sender,out))
          | .Err e => ok (.Err e)) := by
  simp [decrypt_bytes, SliceInput.new, core.mem.replace]
  congr 1

end qum.v3
