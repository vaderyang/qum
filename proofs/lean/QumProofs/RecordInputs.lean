import QumProofs.RecordSpec
import QumProofs.Hmac
import QumProofs.Stream
open Aeneas Aeneas.Std Result

namespace qum.v3

private theorem extend_len (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.val.length+s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ w =>
      vbytes w = vbytes v ++ bvals s ∧ w.val.length = v.val.length+s.val.length ⦄ := by
  step with extend_spec v s h as ⟨w,hw⟩
  exact ⟨hw, by simpa [vbytes,bvals] using congrArg List.length hw⟩

attribute [local step] extend_len

/-- The domain and both full 64-byte digests are precisely the message signed by the driver. -/
theorem signed_message_spec (hh t : Array U8 64#usize) :
    signed_message hh t ⦃ m => vbytes m = QumV3.signedMessage (abytes hh) (abytes t) ⦄ := by
  unfold signed_message
  simp only [lift,bind_ok]
  step*
  · simp [alloc.vec.Vec.with_capacity]; scalar_tac
  · simp [m1_post1,alloc.vec.Vec.with_capacity]; scalar_tac
  · simp [m2_post1,m1_post1,alloc.vec.Vec.with_capacity]; scalar_tac
  · rw [m_post,m2_post,m1_post]
    simp [QumV3.signedMessage,QumV3.domain,vbytes,bvals,abytes,alloc.vec.Vec.with_capacity,Array.to_slice]

/-- The writer and verifier use the same composite domain and registered big-endian ID. -/
theorem composite_message_spec (message : Slice U8) (h : message.length ≤ 151) :
    composite_message message ⦃ m => vbytes m = QumV3.compositeMessage (bvals message) ⦄ := by
  have idBytes : (core.num.U16.to_be_bytes 262#u16).val.map UScalar.val = [1,6] := by
    simp [core.num.U16.to_be_bytes, Array.from_val, BitVec.toBEBytes, BitVec.toLEBytes]
    exact ⟨rfl, rfl⟩
  unfold composite_message
  simp only [show keys.wire.Algorithm.id .MlDsa87SlhDsaShake256s = ok 262#u16 from rfl, lift,bind_ok]
  step*
  all_goals
    simp_all [QumV3.compositeMessage,QumV3.domain,QumV3.u16,vbytes,bvals,COMPOSITE_CONTEXT,
      alloc.vec.Vec.with_capacity,Array.val_to_slice]
  all_goals scalar_tac

/-- Each record authenticates the exact wire prefix following the full header hash. -/
theorem record_aad_spec (hh : Array U8 64#usize) (lengthField : Array U8 4#usize) :
    record_aad hh lengthField ⦃ a => abytes a = abytes hh ++ abytes lengthField ⦄ := by
  unfold record_aad
  step*
  simp only [abytes,s3_post2,s5_post,s4_post,s_post2,s2_post,s1_post,Array.val_to_slice,
    Array.repeat_val,List.setSlice!]
  simp
  rw [List.take_of_length_le (by simp : (hh.val.map (fun x => x.val)).length ≤ 64),
      List.take_of_length_le (by simp : (lengthField.val.map (fun x => x.val)).length ≤ 4)]

/-- The on-the-wire transcript begins with the exact nul-terminated domain. -/
theorem transcript_start_spec :
    transcript_start ⦃ s => keccak.Sha3State.Represents s (QumV3.domain "QUM-v3 payload transcript") ⦄ := by
  unfold transcript_start
  step with keccak.sha3_init_spec as ⟨s,hs⟩
  step with keccak.sha3_update_spec s [] hs TRANSCRIPT as ⟨t,ht⟩
  simpa [TRANSCRIPT,bvals,QumV3.domain,Array.to_slice] using ht

end qum.v3
