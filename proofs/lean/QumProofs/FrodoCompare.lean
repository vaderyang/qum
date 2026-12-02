import QumProofs.FrodoCodec

open Aeneas Aeneas.Std Result

namespace qum.frodokem

private def matchesWord {r c : Usize} (bytes : Slice U8) (start : Nat)
    (matrix : Array (Array U16 c) r) (i j : Nat) : Prop :=
  FrodoSpec.wordAt false (bvals bytes).toArray (start + i*c.val + j) =
    matrix.val[i]!.val[j]!.val

/-- Each packed coefficient agrees at its row-major position. With
    `D = 16` this comparison covers both bytes of every coefficient. -/
def MatrixMatches {r c : Usize} (bytes : Slice U8) (start : Nat)
    (matrix : Array (Array U16 c) r) : Prop :=
  ∀ i < r.val, ∀ j < c.val, matchesWord bytes start matrix i j

private theorem or_eq_zero (x y : U16) :
    x ||| y = 0#u16 ↔ x = 0#u16 ∧ y = 0#u16 := by
  cases x; cases y; simp

private theorem xor_eq_zero (x y : U16) :
    x ^^^ y = 0#u16 ↔ x = y := by
  cases x; cases y; simp

private theorem diff_row {r c : Usize} (bytes : Slice U8) (start : Usize)
    (matrix : Array (Array U16 c) r) (diff : U16) (i j : Usize) (hi : i.val < r.val)
    (hlen : 2*(start.val + r.val*c.val) ≤ bytes.length) :
    matrix_diff_loop0_loop0 bytes start matrix diff i j ⦃ result =>
      result = 0#u16 ↔ diff = 0#u16 ∧
        ∀ k, j.val ≤ k → k < c.val → matchesWord bytes start.val matrix i.val k ⦄ := by
  unfold matrix_diff_loop0_loop0
  split
  · rename_i hlt
    have hj : j.val < c.val := hlt
    have hRow : i.val*c.val + c.val ≤ r.val*c.val := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right c.val (show i.val + 1 ≤ r.val by omega)
    have hWord : 2*(start.val + i.val*c.val+j.val)+1 < bytes.length := by omega
    step as ⟨offset, hOffset⟩
    step as ⟨base, hBase⟩
    step as ⟨idx, hIdx⟩
    step with read_word_spec false bytes idx (by omega) as ⟨word, hRead⟩
    step as ⟨row, hGetRow⟩
    step as ⟨value, hGetValue⟩
    step as ⟨xor, hXor, _⟩
    step as ⟨acc, hAcc, _⟩
    step as ⟨next, hNext⟩
    step with diff_row bytes start matrix acc i next hi hlen as ⟨out, hOut⟩
    have hw : (word = value) ↔ matchesWord bytes start.val matrix i.val j.val := by
      have same := hRead
      rw [hIdx, hBase, hOffset] at same
      unfold matchesWord
      rw [← same, hGetValue]
      have hm : i.val < matrix.val.length := by simpa
      rw [getElem!_pos matrix.val _ hm, ← hGetRow]
      have hr : j.val < row.val.length := by simpa
      rw [getElem!_pos row.val _ hr]
      exact ⟨fun he => congrArg UScalar.val he, UScalar.eq_of_val_eq⟩
    rw [hOut, UScalar.eq_of_val_eq hAcc, UScalar.eq_of_val_eq hXor,
      or_eq_zero, xor_eq_zero, hw, hNext]
    constructor
    · rintro ⟨⟨hd, hEq⟩, hRest⟩
      refine ⟨hd, ?_⟩
      intro k hStart hEnd
      by_cases h : j.val = k
      · simpa [← h] using hEq
      · exact hRest k (by omega) hEnd
    · rintro ⟨hd, hAll⟩
      exact ⟨⟨hd, hAll j.val (by omega) hj⟩, fun k hk hkc => hAll k (by omega) hkc⟩
  · rename_i hge
    have h : c.val ≤ j.val := Nat.le_of_not_gt hge
    simp only [WP.spec_ok]
    exact ⟨fun hd => ⟨hd, fun k h1 h2 => by omega⟩, And.left⟩
termination_by c.val - j.val
decreasing_by scalar_decr_tac

private theorem diff_matrix {r c : Usize} (bytes : Slice U8) (start : Usize)
    (matrix : Array (Array U16 c) r) (diff : U16) (i : Usize)
    (hlen : 2*(start.val + r.val*c.val) ≤ bytes.length) :
    matrix_diff_loop0 bytes start matrix diff i ⦃ result =>
      result = 0#u16 ↔ diff = 0#u16 ∧
        ∀ k, i.val ≤ k → k < r.val → ∀ j < c.val, matchesWord bytes start.val matrix k j ⦄ := by
  unfold matrix_diff_loop0
  split
  · rename_i hi
    step with diff_row bytes start matrix diff i 0#usize hi hlen as ⟨acc, hAcc⟩
    step as ⟨next, hNext⟩
    step with diff_matrix bytes start matrix acc next hlen as ⟨out, hOut⟩
    rw [hOut, hAcc, hNext]
    simp only [Nat.zero_le, true_implies]
    constructor
    · rintro ⟨⟨hd, hEq⟩, hRest⟩
      refine ⟨hd, ?_⟩
      intro k hStart hEnd
      by_cases h : i.val = k
      · simpa [← h] using hEq
      · exact hRest k (by omega) hEnd
    · rintro ⟨hd, hAll⟩
      exact ⟨⟨hd, hAll i.val (by omega) hi⟩, fun k hk hkr => hAll k (by omega) hkr⟩
  · rename_i hge
    have h : r.val ≤ i.val := Nat.le_of_not_gt hge
    simp only [WP.spec_ok]
    exact ⟨fun hd => ⟨hd, fun k h1 h2 => by omega⟩, And.left⟩
termination_by r.val - i.val
decreasing_by scalar_decr_tac

theorem matrix_diff_spec {r c : Usize} (bytes : Slice U8) (start : Usize)
    (matrix : Array (Array U16 c) r) (hlen : 2*(start.val + r.val*c.val) ≤ bytes.length) :
    matrix_diff bytes start matrix ⦃ diff => diff = 0#u16 ↔ MatrixMatches bytes start.val matrix ⦄ := by
  simpa [MatrixMatches] using diff_matrix bytes start matrix 0#u16 0#usize hlen

private theorem select_loop (candidate : Array U8 32#usize) (fallback : Slice U8) (mask : U8)
    (out : Array U8 32#usize) (i : Usize) (hlen : 32 ≤ fallback.length) :
    select_key_loop candidate fallback mask out i ⦃ result => ∀ k < 32, result.val[k]! =
      if i.val ≤ k then fallback.val[k]! ^^^ (mask &&& (candidate.val[k]! ^^^ fallback.val[k]!))
      else out.val[k]! ⦄ := by
  have hSS : SS_LEN.val = 32 := by simp [SS_LEN]
  unfold select_key_loop
  split
  · rename_i hlt
    have hi : i.val < 32 := by
      have : i.val < SS_LEN.val := hlt
      omega
    step*
    rw [result_post k k_post, i6_post, a_post]
    have hk : k < out.val.length := by simpa using k_post
    rw [Array.set_val_eq, getElem!_pos (out.val.set i.val i5) k (by simpa using hk)]
    by_cases he : k = i.val
    · subst k
      simp only [Nat.not_succ_le_self, ite_false, List.getElem_set_self, le_refl, ite_true]
      rw [getElem!_pos fallback.val i.val (by scalar_tac),
        getElem!_pos candidate.val i.val (by simpa using hk), ← i1_post, ← i2_post]
      exact congrArg UScalar.mk (by rw [i5_post1, i4_post1, i3_post1]; rfl)
    · have hj : i.val + 1 ≤ k ↔ i.val ≤ k := by omega
      simp only [hj, List.getElem_set_ne (Ne.symm he), getElem!_pos out.val k hk]
  · rename_i hge
    have hi : 32 ≤ i.val := by
      have : ¬i.val < SS_LEN.val := hge
      omega
    simp only [WP.spec_ok]
    intro k hk
    rw [ite_eq_right (by omega)]
termination_by 32-i.val
decreasing_by scalar_decr_tac

private theorem select_byte (key reject : U8) (same : Bool) :
    reject ^^^ ((if same then 255#u8 else 0#u8) &&& (key ^^^ reject)) =
      if same then key else reject := by
  cases same <;> apply congrArg UScalar.mk <;> simp
  rw [BitVec.xor_comm key.bv reject.bv]
  simp [← BitVec.xor_assoc]

private theorem mask_value (diff : U16) (shifted : U32)
    (hshift : shifted.val = (core.num.U32.wrapping_sub (UScalar.cast .U32 diff) 1#u32).val >>> 16) :
    UScalar.cast .U8 shifted = if diff = 0#u16 then 255#u8 else 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, hshift]
  by_cases h : diff = 0#u16
  · rw [ite_eq_left h, h]
    rfl
  · rw [ite_eq_right h, core.num.U32.wrapping_sub_val_eq, U16.cast_U32_val_eq,
      Nat.shiftRight_eq_div_pow, UScalar.size_def, show (1#u32).val = 1 by rfl]
    simp only [UScalarTy.numBits]
    have hn : diff.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
    have hb : diff.val < 65536 := diff.hBounds
    rw [show diff.val + (2^32 - 1) = diff.val - 1 + 2^32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show diff.val - 1 < 2^32 by omega),
      Nat.div_eq_of_lt (show diff.val - 1 < 2^16 by omega), Nat.zero_mod]
    rfl

open Classical in
/-- Both full-width comparisons must agree for the candidate to be returned.
    The public salt stays part of the ciphertext hashed by the caller. -/
theorem select_key_spec (ct : Slice U8) (b : Array (Array U16 1344#usize) 8#usize)
    (c : Array (Array U16 8#usize) 8#usize) (candidate : Array U8 32#usize)
    (fallback : Slice U8) (hct : 21632 ≤ ct.length) (hf : fallback.length = 32) :
    select_key ct b c candidate fallback ⦃ out =>
      out.val = if MatrixMatches ct 0 b ∧ MatrixMatches ct 10752 c
        then candidate.val else fallback.val ⦄ := by
  classical
  unfold select_key
  step with matrix_diff_spec ct 0#usize b (by scalar_tac) as ⟨d1, hd1⟩
  have hC1 : C1_LEN ⦃ len => len.val = 21504 ⦄ := by unfold C1_LEN N WIDTH; step*
  step with hC1 as ⟨len, hLen⟩
  step as ⟨start2, hStart2⟩
  step with matrix_diff_spec ct start2 c (by scalar_tac) as ⟨d2, hd2⟩
  step as ⟨diff, hDiff, _⟩
  simp only [primitives.ct_barrier, bind_ok]
  step*
  have hEq : diff = 0#u16 ↔ MatrixMatches ct 0 b ∧ MatrixMatches ct 10752 c := by
    rw [UScalar.eq_of_val_eq hDiff, or_eq_zero, hd1, hd2, hStart2, hLen]
  have hm : mask = if MatrixMatches ct 0 b ∧ MatrixMatches ct 10752 c then 255#u8 else 0#u8 := by
    have h := mask_value diff i7 (by simpa only [i6_post, i5_post] using i7_post)
    simpa only [mask_post, hEq] using h
  rw [hm]
  step with select_loop candidate fallback _ _ 0#usize (by omega) as ⟨out, hOut⟩
  by_cases h : MatrixMatches ct 0 b ∧ MatrixMatches ct 10752 c
  all_goals
    simp only [h, ↓reduceIte]
    apply List.ext_getElem (by simp [hf, Slice.length] at *)
    intro k hk hk'
    have h32 : k < 32 := by simpa using hk
    rw [← getElem!_pos out.val k hk, hOut k h32]
    simp only [Nat.zero_le, h, ↓reduceIte]
  · simpa [getElem!_pos candidate.val k hk'] using
      select_byte candidate.val[k]! fallback.val[k]! true
  · simpa [getElem!_pos fallback.val k hk'] using
      select_byte candidate.val[k]! fallback.val[k]! false

private theorem matches_unpack {r c : Usize} (ct : Slice U8) (start : Nat)
    (m : Array (Array U16 c) r) :
    MatrixMatches ct start m ↔
      FrodoSpec.unpack false r.val c.val (((bvals ct).drop (2*start)).take (2*(r.val*c.val))) =
        matrixOf m := by
  constructor
  · intro h
    unfold FrodoSpec.unpack
    apply matrix_congr
    intro i hi j hj
    have hBound : (i+1)*c.val ≤ r.val*c.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hBound
    rw [wordAt_take _ _ _ _ (by omega), wordAt_drop, ← Nat.add_assoc]
    exact h i hi j hj
  · intro h i hi j hj
    unfold matchesWord
    rw [← unpack_part_get _ _ _ _ _ _ _ hi hj, h, matrix_get _ hi hj]
    rfl

/-- The mask selects the exact key bytes for both outcomes of the specification's
    matrix equality test. -/
theorem select_key_bytes_spec (ct : Slice U8) (b : Array (Array U16 1344#usize) 8#usize)
    (c : Array (Array U16 8#usize) 8#usize) (candidate : Array U8 32#usize)
    (fallback : Slice U8) (hct : 21632 ≤ ct.length) (hf : fallback.length = 32) :
    select_key ct b c candidate fallback ⦃ out =>
      let bp := FrodoSpec.unpack false 8 1344 ((bvals ct).take 21504)
      let cp := FrodoSpec.unpack false 8 8 (((bvals ct).drop 21504).take 128)
      abytes out = if bp == matrixOf b && cp == matrixOf c
        then abytes candidate else bvals fallback ⦄ := by
  apply WP.spec_mono (select_key_spec ct b c candidate fallback hct hf)
  intro out hOut
  let bp := FrodoSpec.unpack false 8 1344 ((bvals ct).take 21504)
  let cp := FrodoSpec.unpack false 8 8 (((bvals ct).drop 21504).take 128)
  change abytes out = if (bp == matrixOf b) && (cp == matrixOf c)
    then abytes candidate else bvals fallback
  have hm : (MatrixMatches ct 0 b ∧ MatrixMatches ct 10752 c) ↔
      ((bp == matrixOf b) && (cp == matrixOf c)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, matches_unpack]
    rfl
  by_cases h : ((bp == matrixOf b) && (cp == matrixOf c)) = true
  · rw [ite_eq_left (hm.mpr h)] at hOut
    rw [ite_eq_left h, abytes, hOut]
    rfl
  · rw [ite_eq_right (fun hp => h (hm.mp hp))] at hOut
    rw [ite_eq_right h, abytes, hOut]
    rfl

end qum.frodokem
