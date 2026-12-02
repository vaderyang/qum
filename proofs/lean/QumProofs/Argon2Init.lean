import QumProofs.Argon2Memory

open Aeneas Aeneas.Std Result qum.blake2b

namespace qum.kdf.algorithm

private theorem seed_write (seed : Array U8 72#usize) (out : Array U8 72#usize)
    (offset : Nat) (n : U32)
    (h : out.val = seed.val.setSlice! offset (core.num.U32.to_le_bytes n).val) :
    arrayBytes out = (arrayBytes seed).setSlice! offset (RFC9106.le32 n.val) := by
  simp only [arrayBytes, h, List.map_setSlice!, ← le32_array]

private theorem seed_after_fields (data : RFC7693.Bytes) (lane j : Nat) (h : data.length = 72) :
    ((data.setSlice! 68 (RFC9106.le32 lane)).setSlice! 64 (RFC9106.le32 j)) =
      data.take 64 ++ RFC9106.le32 j ++ RFC9106.le32 lane := by
  have h68 : (data.take 68).length = 68 := by simp [h]
  have hlane : data.setSlice! 68 (RFC9106.le32 lane) = data.take 68 ++ RFC9106.le32 lane := by
    simp [List.setSlice!, h, le32_length]
  rw [hlane]
  simp [List.setSlice!, h68, le32_length, List.take_append, List.take_take]

private theorem seed_replace_index (h0 : RFC7693.Bytes) (lane j k : Nat) (h : h0.length = 64) :
    (h0 ++ RFC9106.le32 j ++ RFC9106.le32 lane).setSlice! 64 (RFC9106.le32 k) =
      h0 ++ RFC9106.le32 k ++ RFC9106.le32 lane := by
  simp [List.setSlice!, h, le32_length, List.drop_append]

private theorem seed_hash_prefix (h0 : RFC7693.Bytes) (lane j : Nat) (h : h0.length = 64) :
    (h0 ++ RFC9106.le32 j ++ RFC9106.le32 lane).take 64 = h0 := by
  simp [h]

private def initLane (h0 : RFC7693.Bytes) (laneLen : Nat) (mem : RFC9106.Memory) (lane : Nat) :
    RFC9106.Memory :=
  (mem.set (lane*laneLen) (RFC9106.initialBlock h0 0 lane)).set
    (lane*laneLen+1) (RFC9106.initialBlock h0 1 lane)

private theorem init_loop (memory : Slice Block) (seed : Array U8 72#usize) (lanes laneLen lane : U32)
    (hl : 2 ≤ laneLen.val) (hm : lanes.val*laneLen.val = memory.length) (hf : memory.length ≤ U32.max) :
    initialize_loop memory seed lanes laneLen lane ⦃ dst nextSeed =>
      dst.length = memory.length ∧ (arrayBytes nextSeed).take 64 = (arrayBytes seed).take 64 ∧
      memoryValues dst = (List.range' lane.val (lanes.val-lane.val)).foldl
        (initLane ((arrayBytes seed).take 64) laneLen.val) (memoryValues memory) ⦄ := by
  unfold initialize_loop
  split
  · have hlt : lane.val < lanes.val := by scalar_tac
    have hrow : lane.val*laneLen.val + laneLen.val ≤ memory.length := by
      rw [← Nat.succ_mul, ← hm]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [lift, bind_ok]
    step as ⟨lanePart, putLane, _, hlanePart, hputLane⟩
    step as ⟨laneBytes, hLaneBytes⟩
    have swLane : arrayBytes (putLane laneBytes) =
        (arrayBytes seed).setSlice! 68 (RFC9106.le32 lane.val) := by
      apply seed_write
      simp [hputLane, hLaneBytes]
    step as ⟨indexPart, putIndex, _, hindexPart, hputIndex⟩
    step as ⟨indexBytes, hIndexBytes⟩
    step as ⟨start, hstart⟩
    have sw0 : arrayBytes (putIndex indexBytes) =
        (arrayBytes seed).take 64 ++ RFC9106.le32 0 ++ RFC9106.le32 lane.val := by
      have sw := seed_write (putLane laneBytes) (putIndex indexBytes) 64 0#u32
        (by simp [hputIndex, hIndexBytes])
      rw [sw, swLane]
      exact seed_after_fields _ _ _ (by simp)
    step with initial_block_spec as ⟨block0, hb0⟩
    step with update_memory as ⟨mem1, hmem1, hval1⟩
    step as ⟨indexPart', putIndex', _, hindexPart', hputIndex'⟩
    step as ⟨indexBytes', hIndexBytes'⟩
    have sw1 : arrayBytes (putIndex' indexBytes') =
        (arrayBytes seed).take 64 ++ RFC9106.le32 1 ++ RFC9106.le32 lane.val := by
      have sw := seed_write (putIndex indexBytes) (putIndex' indexBytes') 64 1#u32
        (by simp [hputIndex', hIndexBytes'])
      rw [sw, sw0]
      exact seed_replace_index _ _ _ _ (by simp)
    step with initial_block_spec as ⟨block1, hb1⟩
    step as ⟨index, hindex⟩
    step with update_memory as ⟨mem2, hmem2, hval2⟩
    step as ⟨l, hn⟩
    have hm2 : lanes.val*laneLen.val = mem2.length := hm.trans (hmem2.trans hmem1).symm
    have hf2 : mem2.length ≤ U32.max := by omega
    step with init_loop mem2 (putIndex' indexBytes') lanes laneLen l hl hm2 hf2
      as ⟨dst, outSeed, hdst, hSeed, hValues⟩
    have hprefix : (arrayBytes (putIndex' indexBytes')).take 64 = (arrayBytes seed).take 64 := by
      rw [sw1]
      exact seed_hash_prefix _ _ _ (by simp)
    refine ⟨hdst.trans (hmem2.trans hmem1), hSeed.trans hprefix, ?_⟩
    rw [hValues, hprefix, show lanes.val-lane.val = (lanes.val-l.val)+1 by scalar_tac,
      List.range'_succ, List.foldl_cons, hval2, hval1, U32.cast_Usize_val_eq,
      U32.cast_Usize_val_eq, hindex, hstart, hb0, hb1, sw0, sw1, hn]
    rfl
  · simp [show lanes.val-lane.val = 0 by scalar_tac]
termination_by lanes.val-lane.val
decreasing_by scalar_decr_tac

@[step] theorem initialize_spec (memory : Slice Block) (seed : Array U8 72#usize) (lanes laneLen : U32)
    (hl : 2 ≤ laneLen.val) (hm : lanes.val*laneLen.val = memory.length) (hf : memory.length ≤ U32.max) :
    kdf.algorithm.initialize memory seed lanes laneLen ⦃ dst wiped =>
      dst.length = memory.length ∧ (arrayBytes wiped = List.replicate 72 0) ∧
      memoryValues dst = (List.range lanes.val).foldl
        (initLane ((arrayBytes seed).take 64) laneLen.val) (memoryValues memory) ⦄ := by
  unfold kdf.algorithm.initialize
  step with init_loop memory seed lanes laneLen 0#u32 hl hm hf as ⟨dst, next, hd, _, hv⟩
  step as ⟨s, back, hs, hb⟩
  simp only [primitives.wipe_bytes, bind_ok, WP.spec_ok, WP.uncurry']
  refine ⟨hd, ?_, by simpa [List.range_eq_range'] using hv⟩
  rw [hb, array_bytes_from_slice next _ (by simp [Slice.length, hs])]
  simp [byteValues, hs]

theorem initialize_memory_spec (memory : Slice Block) (seed : Array U8 72#usize) (lanes laneLen : U32)
    (s : Nat) (hlen : laneLen.val = 4*s) (hs : 2 ≤ s)
    (hm : lanes.val*laneLen.val = memory.length) (hf : memory.length ≤ U32.max)
    (hz : memoryValues memory = List.replicate memory.length RFC9106.zero) :
    kdf.algorithm.initialize memory seed lanes laneLen ⦃ dst wiped =>
      dst.length = memory.length ∧ arrayBytes wiped = List.replicate 72 0 ∧
      memoryValues dst = RFC9106.initializeMemory ((arrayBytes seed).take 64) lanes.val s ⦄ := by
  apply WP.spec_mono (initialize_spec memory seed lanes laneLen (by omega) hm hf)
  rintro ⟨dst, wiped⟩ ⟨hd, hw, hv⟩
  refine ⟨hd, hw, ?_⟩
  rw [RFC9106.initializeMemory, ← hlen, hm, ← hz]
  exact hv

end qum.kdf.algorithm
