import QumProofs.Argon2Compression
import QumProofs.Argon2Hash

open Aeneas Aeneas.Std Result qum.blake2b

namespace qum.kdf.algorithm

def memoryValues (memory : Slice Block) : RFC9106.Memory := memory.val.map wordValues

@[simp] theorem memoryValues_length (memory : Slice Block) :
    (memoryValues memory).length = memory.length := by
  simp [memoryValues, Slice.length]

theorem index_memory (memory : Slice Block) (i : Usize) (hi : i.val < memory.length) :
    Slice.index_usize memory i ⦃ block => wordValues block = (memoryValues memory)[i.val]! ⦄ := by
  step
  rw [block_post, memoryValues, getElem!_pos _ _ (by simpa [Slice.length] using hi), List.getElem_map]

theorem update_memory (memory : Slice Block) (i : Usize) (block : Block) (hi : i.val < memory.length) :
    Slice.update memory i block ⦃ mem => mem.length = memory.length ∧
      memoryValues mem = (memoryValues memory).set i.val (wordValues block) ⦄ := by
  step
  simp [mem_post, Slice.length, memoryValues, Slice.set_val_eq, List.map_set]

@[simp] theorem zero_block_values : wordValues (Array.repeat 128#usize 0#u64) = RFC9106.zero := by
  simp [wordValues, RFC9106.zero]

attribute [local irreducible] Array.repeat

set_option maxRecDepth 4096 in
@[step] theorem initial_block_spec (seed : Array U8 72#usize) :
    initial_block seed ⦃ out => wordValues out =
      RFC7693.words (RFC9106.hashLong (arrayBytes seed) 1024) 128 ⦄ := by
  unfold initial_block
  simp only [lift, bind_ok, Array.to_slice_mut]
  step with hash_long_spec as ⟨bytes, hlen, hbytes⟩
  let buf := Array.repeat 1024#usize 0#u8
  let result := Array.repeat 128#usize 0#u64
  have hlen0 := hlen.trans (Array.length_to_slice buf)
  have he : byteValues (buf.from_slice bytes).to_slice =
      RFC9106.hashLong (arrayBytes seed) 1024 := by
    rw [bytes_to_slice, array_bytes_from_slice buf bytes hlen0, hbytes, bytes_to_slice,
      Array.length_to_slice]
    rfl
  step with read_words_spec as ⟨words, hwlen, hw⟩
  rw [Array.length_to_slice] at hwlen hw
  simp only [primitives.wipe_bytes, bind_ok, WP.spec_ok]
  unfold wordValues
  rw [Array.from_slice_val result words hwlen]
  change sliceWords words = _
  rw [hw, he]
  rfl

private theorem final_block_loop (memory : Slice Block) (lanes laneLen : U32) (last : Block) (lane : U32)
    (hl : 0 < laneLen.val) (hm : lanes.val*laneLen.val = memory.length)
    (hfit : memory.length ≤ U32.max) :
    finalize_loop memory lanes laneLen last lane ⦃ out => wordValues out =
      (List.range' lane.val (lanes.val-lane.val)).foldl
        (fun acc l => RFC9106.xorBlock acc (memoryValues memory)[(l+1)*laneLen.val-1]!)
        (wordValues last) ⦄ := by
  unfold finalize_loop
  split
  · rename_i hlt
    step as ⟨lane1, hlane1⟩
    have hle : lane1.val ≤ lanes.val := by scalar_tac
    have hprod := Nat.mul_le_mul_right laneLen.val hle
    have hpos : 0 < lane1.val*laneLen.val := Nat.mul_pos (by omega) hl
    step as ⟨laneEnd, hend⟩
    step as ⟨index, hidx, _⟩
    simp only [lift, bind_ok]
    step with index_memory as ⟨block, hb⟩
    step with xor_block_spec as ⟨next, hn⟩
    step with final_block_loop memory lanes laneLen next lane1 hl hm hfit as ⟨out, ho⟩
    rw [ho, show lanes.val-lane.val = (lanes.val-lane1.val)+1 by scalar_tac,
      List.range'_succ, List.foldl_cons, hn, hb, U32.cast_Usize_val_eq, hidx, hend, hlane1]
  · simp [show lanes.val-lane.val = 0 by scalar_tac]
termination_by lanes.val-lane.val
decreasing_by scalar_decr_tac

set_option maxRecDepth 4096 in
@[step] theorem finalize_spec (memory : Slice Block) (lanes laneLen : U32) (out : Slice U8)
    (hl : 0 < laneLen.val) (hm : lanes.val*laneLen.val = memory.length)
    (hfit : memory.length ≤ U32.max) (ht : out.length ≤ U32.max) :
    finalize memory lanes laneLen out ⦃ dst => dst.length = out.length ∧
      byteValues dst = RFC9106.finalize (memoryValues memory) lanes.val laneLen.val out.length ⦄ := by
  unfold finalize
  step with final_block_loop memory lanes laneLen _ 0#u32 hl hm hfit as ⟨last, hlast⟩
  simp only [lift, bind_ok, Array.to_slice_mut]
  step with write_words_spec as ⟨bytes, hlen, hbytes⟩
  simp only [primitives.wipe_lanes, bind_ok]
  let buf := Array.repeat 1024#usize 0#u8
  have hlen0 := hlen.trans (Array.length_to_slice buf)
  have hencoded : byteValues (buf.from_slice bytes).to_slice =
      RFC7693.bytes (RFC9106.finalBlock (memoryValues memory) lanes.val laneLen.val) 1024 := by
    rw [bytes_to_slice, array_bytes_from_slice buf bytes hlen0, hbytes, words_to_slice, hlast,
      Array.length_to_slice]
    simp [RFC9106.finalBlock, List.range_eq_range']
  step with hash_long_spec as ⟨dst, hd, hdst⟩
  simp only [primitives.wipe_bytes, bind_ok, WP.spec_ok]
  exact ⟨hd, by rw [hdst, hencoded, RFC9106.finalize]⟩

end qum.kdf.algorithm
