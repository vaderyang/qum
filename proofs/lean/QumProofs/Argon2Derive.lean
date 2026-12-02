import QumProofs.Argon2Fill
import QumProofs.Argon2Init

open Aeneas Aeneas.Std Result qum.blake2b

namespace qum.kdf.algorithm

private theorem wipe_matrix_loop (mem : Slice Block) (i : Usize) :
    derive_loop mem i ⦃ dst => dst.length = mem.length ∧
      memoryValues dst = (memoryValues mem).take i.val ++
        List.replicate (mem.length-i.val) RFC9106.zero ⦄ := by
  unfold derive_loop
  dsimp only
  split
  · have hi : i.val < mem.length := by scalar_tac
    step as ⟨old, back, _, hback⟩
    simp only [primitives.wipe_lanes, bind_ok]
    step as ⟨j, hj⟩
    let next := back (Array.repeat 128#usize 0#u64)
    have hlen : next.length = mem.length := by
      simp [next, hback, Slice.length, Slice.set_val_eq]
    have hv : memoryValues next = (memoryValues mem).set i.val RFC9106.zero := by
      simp only [next, hback, memoryValues, Slice.set_val_eq, List.map_set]
      rw [zero_block_values]
    step with wipe_matrix_loop next j as ⟨dst, hd, hm⟩
    refine ⟨hd.trans hlen, ?_⟩
    rw [hm, hlen, hv, hj, take_set_next _ _ _ (by simpa using hi),
      show mem.length-i.val = (mem.length-(i.val+1))+1 by omega, List.replicate_succ]
    simp
  · have hge : mem.length ≤ i.val := by scalar_tac
    have ht : (memoryValues mem).take i.val = memoryValues mem :=
      List.take_of_length_le (by simpa using hge)
    simp [ht, Nat.sub_eq_zero_of_le hge]
termination_by mem.length-i.val
decreasing_by scalar_decr_tac

private theorem rounded_layout (mem : Slice Block) (settings : Settings)
    (hp : 0 < settings.lanes.val) (hm : 8*settings.lanes.val ≤ settings.m_cost.val)
    (hs : settings.segment_len.val = settings.m_cost.val/(4*settings.lanes.val))
    (hlen : mem.length = settings.lanes.val*(4*settings.segment_len.val)) :
    MatrixFits mem settings.lanes settings.segment_len := by
  have hdiv : 0 < 4*settings.lanes.val := by omega
  have hseg : 2 ≤ settings.segment_len.val := by
    rw [hs, Nat.le_div_iff_mul_le hdiv]
    omega
  have hmem : mem.length ≤ settings.m_cost.val := by
    rw [hlen, hs, show settings.lanes.val * (4 * (settings.m_cost.val/(4*settings.lanes.val))) =
        (settings.m_cost.val/(4*settings.lanes.val)) * (4*settings.lanes.val) by ac_rfl]
    apply Nat.div_mul_le_self
  exact ⟨hp, hseg, hlen, by scalar_tac⟩

/-- Given the zeroed allocation of RFC size and a tag buffer, the extracted
    data path derives the RFC tag and zeroes the modeled memory matrix. -/
@[step] theorem derive_spec (password salt secret ad : Slice U8)
    (settings : Settings) (memory : Slice Block) (out : Slice U8)
    (valid : RFC9106.valid (byteValues password) (byteValues salt) (byteValues secret) (byteValues ad)
        settings.passes.val settings.m_cost.val settings.lanes.val out.length)
    (hs : settings.segment_len.val = settings.m_cost.val/(4*settings.lanes.val))
    (hm : memory.length = settings.lanes.val*(4*settings.segment_len.val))
    (hz : memoryValues memory = List.replicate memory.length RFC9106.zero) :
    derive password salt secret ad settings memory out ⦃ wiped dst =>
      wiped.length = memory.length ∧ memoryValues wiped = List.replicate memory.length RFC9106.zero ∧
      dst.length = out.length ∧ byteValues dst =
        RFC9106.output (byteValues password) (byteValues salt) (byteValues secret) (byteValues ad)
          settings.passes.val settings.m_cost.val settings.lanes.val out.length ⦄ := by
  have ⟨hp, _, hm8, _, _, _, _, htag, _⟩ := valid
  have hfits := rounded_layout memory settings hp hm8 hs hm
  have hseg := hfits.segment
  have hsize := hfits.fit
  have hmul : 4*settings.segment_len.val ≤ U32.max := by
    have := Nat.le_mul_of_pos_left (4*settings.segment_len.val) hp
    omega
  have htag' : out.length ≤ U32.max := by scalar_tac
  have hcast : (UScalar.cast .U32 out.len).val = out.length := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  unfold derive
  simp only [lift, bind_ok]
  step as ⟨head, restore, _, hplen, hrestore⟩
  step with initial_hash_spec as ⟨digest, hd64, hdigest⟩
  step as ⟨laneLen, hlen⟩
  have hhead : (arrayBytes (restore digest)).take 64 = byteValues digest := by
    have he : arrayBytes (restore digest) =
        (arrayBytes (Array.repeat 72#usize 0#u8)).setSlice! 0 (byteValues digest) := by
      simp only [arrayBytes, byteValues, hrestore, List.map_setSlice!]
    rw [he]
    have hd : (byteValues digest).length = 64 := by simpa using hd64
    simp [List.setSlice!, hd]
  step with initialize_memory_spec memory (restore digest) settings.lanes laneLen
    settings.segment_len.val hlen hseg (by rw [hlen, hm]) hsize hz as ⟨mem1, _, hm1, _, hm1val⟩
  have hfit1 : MatrixFits mem1 settings.lanes settings.segment_len :=
    ⟨hp, hseg, hm1.trans hm, hm1 ▸ hsize⟩
  step with fill_spec mem1 settings.passes settings.lanes settings.segment_len hfit1 as ⟨mem2, hm2, hm2val⟩
  have hlen2 : settings.lanes.val*laneLen.val = mem2.length := by rw [hlen, hm2, hm1, hm]
  step with finalize_spec mem2 settings.lanes laneLen out (by omega) hlen2 (by omega) htag'
    as ⟨dst, hd, hval⟩
  step with wipe_matrix_loop mem2 0#usize as ⟨wiped, hw, hwVal⟩
  refine ⟨by omega, ?_, hd, ?_⟩
  · simpa [hm2, hm1] using hwVal
  · rw [hval, hm2val, hm1val, hhead, hdigest, hcast, hlen, hs, RFC9106.output]

end qum.kdf.algorithm
