import QumProofs.Blake2bBytes

open Aeneas Aeneas.Std Result

namespace qum.blake2b

def Hasher.model (s : Hasher) : RFC7693.State :=
  ⟨wordValues s.h, (arrayBytes s.block).take s.used.val, s.compressed.val⟩

def Hasher.byteCount (s : Hasher) : Nat := s.compressed.val + s.used.val

@[step] theorem Hasher.new_spec (n : Usize) :
    Hasher.new n ⦃ out => out.model = RFC7693.init n.val ∧ out.used.val = 0 ∧ out.byteCount = 0 ⦄ := by
  unfold Hasher.new
  simp only [lift, bind_ok]
  step with index_word as ⟨iv0, h0⟩
  step with update_word as ⟨h, hh⟩
  simp [Hasher.model, Hasher.byteCount, RFC7693.init, hh, h0, iv_values, BitVec.xor_assoc]

@[step] private theorem Hasher.compress_block_spec (s : Hasher) (count : U128) (last : Bool) :
    Hasher.compress_block s count last ⦃ out => out.block = s.block ∧ out.used = s.used ∧
      out.compressed = s.compressed ∧ wordValues out.h =
        RFC7693.compress (wordValues s.h) (RFC7693.words (arrayBytes s.block) 16) count.val last ⦄ := by
  unfold Hasher.compress_block
  step as ⟨input, hin⟩
  step as ⟨words, back, hwords, hback⟩
  have hwlen : words.length = 16 := by simp [Slice.length, hwords]
  step with read_words_spec input words (by simp [hwlen, hin]) as ⟨output, hlen, hout⟩
  have hm : wordValues (back output) = RFC7693.words (arrayBytes s.block) 16 := by
    unfold wordValues
    rw [hback, Array.from_slice_val _ _ (by simpa [Slice.length, hwlen] using hlen)]
    simpa [sliceWords, hin, hwlen] using hout
  step with compress_spec as ⟨h, hh⟩
  simp [primitives.wipe_lanes, hh, hm]

theorem take_set_next {α : Type} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i+1) = l.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h),
    List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]

@[step] private theorem Hasher.push_byte_spec (s : Hasher) (b : U8) (hu : s.used.val ≤ 128)
    (hc : s.byteCount+1 ≤ U128.max) :
    Hasher.push_byte s b ⦃ out => out.model = RFC7693.absorbByte s.model b.bv ∧
      out.used.val ≤ 128 ∧ out.byteCount = s.byteCount+1 ⦄ := by
  have plen : s.model.pending.length = s.used.val := by
    simp [Hasher.model, Nat.min_eq_left hu]
  have each (block : Array U8 128#usize) (i : Usize) (hi : i.val < 128) :
      (arrayBytes (block.set i b)).take (i.val+1) =
        (arrayBytes block).take i.val ++ [b.bv] := by
    rw [arrayBytes_set, take_set_next _ _ _ (by simpa using hi)]
  unfold Hasher.push_byte
  by_cases hf : s.used = 128#usize
  · have hf' : s.used.val = 128 := by scalar_tac
    have hcount : s.compressed.val + 128 ≤ U128.max := by
      simp [Hasher.byteCount, hf'] at hc
      omega
    simp only [hf, ite_true]
    step as ⟨count, hcount'⟩
    step with Hasher.compress_block_spec as ⟨state, hb, _, hcomp, hhash⟩
    step as ⟨block, hblock⟩
    step as ⟨i, hi⟩
    have htake : (arrayBytes s.block).take 128 = arrayBytes s.block :=
      List.take_of_length_le (by simp)
    have hdata := each state.block 0#usize (by decide)
    have hfull : s.model.pending.length = 128 := plen.trans hf'
    rw [RFC7693.absorbByte, ite_eq_left hfull]
    simp [Hasher.model, hhash, hcomp, Hasher.byteCount, hcount', hi, hblock, hb, htake, hf']
    simpa [hb] using hdata
  · have hf' : s.used.val < 128 := by scalar_tac
    simp only [hf, reduceIte, bind_ok]
    step as ⟨block, hblock⟩
    step as ⟨i, hi⟩
    rw [RFC7693.absorbByte, ite_eq_right (by omega : s.model.pending.length ≠ 128)]
    have ht : (arrayBytes block).take i.val =
        (arrayBytes s.block).take s.used.val ++ [b.bv] := by
      rw [hblock, hi, each _ _ hf']
    refine ⟨by simp [Hasher.model, ht], by omega, ?_⟩
    simp [Hasher.byteCount, hi, Nat.add_assoc]

private theorem Hasher.update_loop_spec (s : Hasher) (input : Slice U8) (i : Usize)
    (hu : s.used.val ≤ 128) (hc : s.byteCount + (input.length-i.val) ≤ U128.max) :
    Hasher.update_loop s input i ⦃ out =>
      out.model = RFC7693.update s.model ((byteValues input).drop i.val) ∧
      out.used.val ≤ 128 ∧ out.byteCount = s.byteCount + (input.length-i.val) ⦄ := by
  unfold Hasher.update_loop
  dsimp only
  split
  · have hi : i.val < input.length := by scalar_tac
    step with index_byte as ⟨b, hb⟩
    step with Hasher.push_byte_spec s b hu (by omega) as ⟨s', hs', hused, hbytes⟩
    step as ⟨j, hj⟩
    step with Hasher.update_loop_spec s' input j hused (by omega) as ⟨out, ho, hou, hoc⟩
    have hdrop := List.drop_eq_getElem_cons (l := byteValues input) (i := i.val) (by simpa using hi)
    refine ⟨?_, hou, by omega⟩
    simp only [ho, hs', hj, hb, hdrop, RFC7693.update, List.foldl_cons,
      getElem!_pos (byteValues input) i.val (by simpa using hi)]
  · have hlen : input.length ≤ i.val := by scalar_tac
    have hdrop : (byteValues input).drop i.val = [] := List.drop_eq_nil_of_le (by simpa using hlen)
    simp [hdrop, RFC7693.update, hu, Nat.sub_eq_zero_of_le hlen]
termination_by input.length-i.val
decreasing_by scalar_decr_tac

@[step] theorem Hasher.update_spec (s : Hasher) (input : Slice U8)
    (hu : s.used.val ≤ 128) (hc : s.byteCount + input.length ≤ U128.max) :
    Hasher.update s input ⦃ out => out.model = RFC7693.update s.model (byteValues input) ∧
      out.used.val ≤ 128 ∧ out.byteCount = s.byteCount + input.length ⦄ := by
  simpa using Hasher.update_loop_spec s input 0#usize hu (by simpa using hc)

private theorem pad_loop_spec (a : Array U8 128#usize) (i : Usize) :
    Hasher.finish_loop a i ⦃ out => arrayBytes out =
      (arrayBytes a).take i.val ++ List.replicate (128-i.val) 0 ⦄ := by
  unfold Hasher.finish_loop
  split
  · have hi : i.val < 128 := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨j, hj⟩
    step with pad_loop_spec b j as ⟨out, hout⟩
    rw [hout, hb, arrayBytes_set, hj, take_set_next _ _ _ (by simpa using hi),
      show 128-i.val = (128-(i.val+1))+1 by omega, List.replicate_succ]
    simp
  · have hge : 128 ≤ i.val := by scalar_tac
    have ht : (arrayBytes a).take i.val = arrayBytes a := List.take_of_length_le (by simpa using hge)
    simp [ht, Nat.sub_eq_zero_of_le hge]
termination_by 128-i.val
decreasing_by scalar_decr_tac

@[step] theorem Hasher.finish_spec (s : Hasher) (out : Slice U8)
    (hu : s.used.val ≤ 128) (hc : s.byteCount ≤ U128.max) (h : out.length ≤ 64) :
    Hasher.finish s out ⦃ dst => dst.length = out.length ∧
      byteValues dst = RFC7693.finish s.model out.length ⦄ := by
  unfold Hasher.finish
  step with pad_loop_spec as ⟨block, hblock⟩
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U128 s.used).val = s.used.val := by
    simp [UScalar.cast_val_eq]
    scalar_tac
  have hfit : s.compressed.val + (UScalar.cast .U128 s.used).val ≤ U128.max := by
    simpa [Hasher.byteCount, hcast] using hc
  step as ⟨count, hcount⟩
  step with Hasher.compress_block_spec as ⟨state, hb, _, _, hhash⟩
  step with write_words_spec as ⟨dst, hd, hbytes⟩
  simp [primitives.wipe_lanes, primitives.wipe_bytes, Array.to_slice_mut, hd, hbytes, hhash, hblock, hcount,
    hcast, RFC7693.finish, Hasher.model, Nat.min_eq_left hu]

@[step] theorem hash_spec (input out : Slice U8) (h : out.length ≤ 64) :
    hash input out ⦃ dst => dst.length = out.length ∧
      byteValues dst = RFC7693.hash (byteValues input) out.length ⦄ := by
  unfold hash
  step with Hasher.new_spec as ⟨state, hstate, hus, hcount⟩
  have hfit : state.byteCount + input.length ≤ U128.max := by
    rw [hcount, Nat.zero_add]
    apply le_trans (Slice.length_ineq input)
    rcases Usize.bounds_eq with hw | hw <;> rw [hw] <;> simp [U32.max, U32.numBits,
      U64.max, U64.numBits, U128.max, U128.numBits]
  step with Hasher.update_spec state input (by scalar_tac) hfit as ⟨s, hs, hu, hc⟩
  step with Hasher.finish_spec s out hu (by omega) h as ⟨dst, hd, hb⟩
  exact ⟨hd, by simp [hb, hs, hstate, RFC7693.hash]⟩

end qum.blake2b
