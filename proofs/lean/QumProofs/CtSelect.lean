import Qum.Funs
open Aeneas Aeneas.Std Result

namespace qum

@[step] theorem CT_LEN_spec : kpke.CT_LEN ⦃ x => x.val = 1088 ⦄ := by
  unfold kpke.CT_LEN kpke.C1_LEN kpke.DU kpke.DV kpke.K
  step*

theorem implicit_rejection.diff_zero (diff a b : U8) :
    diff ||| (a ^^^ b) = 0#u8 ↔ diff = 0#u8 ∧ a = b := by
  cases diff; cases a; cases b; simp

/-- The accumulated difference is zero exactly when the incoming difference is
    zero and all bytes from the current index onward match. -/
private theorem ciphertext_diff_loop_spec {n : Usize} (a b : Array U8 n) (diff : U8) (i : Usize) :
    implicit_rejection.ciphertext_diff_loop a b diff i ⦃ d =>
      d = 0#u8 ↔ diff = 0#u8 ∧ a.val.drop i.val = b.val.drop i.val ⦄ := by
  unfold implicit_rejection.ciphertext_diff_loop
  split
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by scalar_tac
    step*
    rw [d_post, i4_post,
      show diff1 = diff ||| (i1 ^^^ i2) by
        apply UScalar.eq_of_val_eq
        rw [diff1_post, UScalar.eq_of_val_eq i3_post],
      implicit_rejection.diff_zero, i1_post, i2_post,
      List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, List.cons.injEq, and_assoc]
  · simp only [WP.spec_ok, List.drop_of_length_le (show a.val.length ≤ i.val by scalar_tac),
      List.drop_of_length_le (show b.val.length ≤ i.val by scalar_tac), and_true]
termination_by n.val-i.val
decreasing_by scalar_decr_tac

@[step] theorem ciphertext_diff_spec_for {n : Usize} (a b : Array U8 n) :
    implicit_rejection.ciphertext_diff a b ⦃ d => d = 0#u8 ↔ a = b ⦄ := by
  unfold implicit_rejection.ciphertext_diff
  step with ciphertext_diff_loop_spec a b 0#u8 0#usize as ⟨d, hd⟩
  simpa [Array.eq_iff] using hd

/-- The 32-bit subtraction underflows only for a zero input byte. -/
theorem implicit_rejection.mask_value (diff : U8) (shifted : U32)
    (hshift : shifted.val = (core.num.U32.wrapping_sub (UScalar.cast .U32 diff) 1#u32).val >>> 8) :
    UScalar.cast .U8 shifted = if diff = 0#u8 then 255#u8 else 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, hshift]
  by_cases h : diff = 0#u8
  · rw [ite_eq_left h, h]
    rfl
  · rw [ite_eq_right h, core.num.U32.wrapping_sub_val_eq, U8.cast_U32_val_eq,
      Nat.shiftRight_eq_div_pow, UScalar.size_def, show (1#u32).val = 1 by rfl]
    simp only [UScalarTy.numBits]
    have hn : diff.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
    have hb : diff.val < 256 := diff.hBounds
    rw [show diff.val + (2^32 - 1) = diff.val - 1 + 2^32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show diff.val - 1 < 2^32 by omega),
      Nat.div_eq_of_lt (show diff.val - 1 < 2^8 by omega), Nat.zero_mod]
    rfl

/-- Each iteration replaces one output byte with the masked selection. -/
private theorem select_loop_spec (key reject : Array U8 32#usize) (mask : U8)
    (out : Array U8 32#usize) (i : Usize) :
    implicit_rejection.ct_select_loop key reject mask out i ⦃ result => ∀ j < 32, result.val[j]! =
      if i.val ≤ j then reject.val[j]! ^^^ (mask &&& (key.val[j]! ^^^ reject.val[j]!))
      else out.val[j]! ⦄ := by
  unfold implicit_rejection.ct_select_loop
  split
  · step*
    rw [result_post j j_post, i6_post, a_post]
    have hj : j < out.val.length := by simpa using j_post
    rw [Array.set_val_eq, getElem!_pos (out.val.set i.val i5) j (by simpa using hj)]
    by_cases he : j = i.val
    · subst j
      simp only [Nat.not_succ_le_self, ite_false, List.getElem_set_self, le_refl, ite_true]
      rw [getElem!_pos reject.val i.val (by simpa using hj),
        getElem!_pos key.val i.val (by simpa using hj), ← i1_post, ← i2_post]
      exact congrArg UScalar.mk (by rw [i5_post1, i4_post1, i3_post1]; rfl)
    · have hj' : i.val + 1 ≤ j ↔ i.val ≤ j := by omega
      simp only [hj', List.getElem_set_ne (Ne.symm he), getElem!_pos out.val j hj]
  · simp only [WP.spec_ok]
    intro j hj
    rw [ite_eq_right (by scalar_tac)]
termination_by 32-i.val
decreasing_by scalar_decr_tac

private theorem select_byte (key reject : U8) (same : Bool) :
    reject ^^^ ((if same then 255#u8 else 0#u8) &&& (key ^^^ reject)) =
      if same then key else reject := by
  cases same <;> apply congrArg UScalar.mk <;> simp
  rw [BitVec.xor_comm key.bv reject.bv]
  simp [← BitVec.xor_assoc]

/-- ML-KEM implicit rejection selects the candidate key exactly on ciphertext equality. -/
@[step] theorem ct_select_spec_for {n : Usize} (key reject : Array U8 32#usize) (ct ct2 : Array U8 n) :
    implicit_rejection.ct_select key reject ct ct2 ⦃ out => out = if ct = ct2 then key else reject ⦄ := by
  unfold implicit_rejection.ct_select
  step with ciphertext_diff_spec_for ct ct2 as ⟨diff, hd⟩
  step*
  have hm : mask = if ct = ct2 then 255#u8 else 0#u8 := by
    have h := implicit_rejection.mask_value diff i2 (by simpa only [i1_post, i_post] using i2_post)
    simpa only [mask_post, hd] using h
  rw [hm]
  step with select_loop_spec _ _ _ _ _ as ⟨out, hout⟩
  apply (Array.eq_iff ..).mpr
  apply List.ext_getElem (by simp)
  intro j ho ht
  have h : j < 32 := by simpa using ho
  rw [← getElem!_pos _ j ho, ← getElem!_pos _ j ht, hout j h]
  by_cases he : ct = ct2
  · simpa [he] using select_byte key.val[j]! reject.val[j]! true
  · simpa [he] using select_byte key.val[j]! reject.val[j]! false

theorem ciphertext_diff_spec (a b : Array U8 1088#usize) :
    implicit_rejection.ciphertext_diff a b ⦃ d => d = 0#u8 ↔ a = b ⦄ :=
  ciphertext_diff_spec_for a b

/-- The original ML-KEM-768 selector theorem. -/
theorem ct_select_spec (key reject : Array U8 32#usize) (ct ct2 : Array U8 1088#usize) :
    implicit_rejection.ct_select key reject ct ct2 ⦃ out => out = if ct = ct2 then key else reject ⦄ :=
  ct_select_spec_for key reject ct ct2

end qum
