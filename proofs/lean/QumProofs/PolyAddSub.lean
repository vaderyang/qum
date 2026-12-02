import QumProofs.RoundTrip
open Aeneas Aeneas.Std Result

/-!
# `poly_add` and `poly_sub` (src/ntt.rs) compute addition and subtraction in R_q
-/

namespace qum.ntt

/-- Writing `z[j]` at position `j` moves the boundary of "prefix of `l`, then
    suffix of `z`" by one. -/
theorem take_set_drop {α : Type} (l z : List α) (j : Nat) (hl : j < l.length)
    (hz : j < z.length) :
    (l.set j z[j]).take (j + 1) ++ z.drop (j + 1) = l.take j ++ z.drop j := by
  induction l generalizing z j with
  | nil => simp at hl
  | cons a t ih =>
    cases z with
    | nil => simp at hz
    | cons b u =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hl hz
        simp only [List.getElem_cons_succ, List.set_cons_succ, List.take_succ_cons,
          List.drop_succ_cons, List.cons_append, ih u j hl hz]

/-- Changing position `j` does not affect entries after `j` of a `zipWith`. -/
theorem drop_zipWith_set {α β γ : Type} (op : α → β → γ) (l : List α) (m : List β) (j : Nat)
    (x : α) : (List.zipWith op (l.set j x) m).drop (j + 1) = (List.zipWith op l m).drop (j + 1) := by
  induction l generalizing m j with
  | nil => simp
  | cons a t ih =>
    cases m with
    | nil => simp
    | cons b u =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.set_cons_succ, List.zipWith_cons_cons, List.drop_succ_cons]
        exact ih u j

/-- Loop of `poly_add` (in place on `a`) from index `i` on. -/
@[step]
theorem poly_add_loop_spec (a b : Array U16 256#usize) (i : Usize) (ha : Wf a) (hb : Wf b)
    (hi : i.val ≤ 256) :
    poly_add_loop a b i ⦃ r =>
      Wf r ∧ toPoly r = (toPoly a).take i.val ++ (Spec.polyAdd (toPoly a) (toPoly b)).drop i.val ⦄ := by
  unfold poly_add_loop
  split
  · rename_i hlt
    simp only [N] at hlt
    have hil : i.val < a.val.length := by rw [length_val]; scalar_tac
    have hib : i.val < b.val.length := by rw [length_val]; scalar_tac
    have ha' := Wf_get ha i.val hil
    have hb' := Wf_get hb i.val hib
    step*
    case ha => rw [a1_post]; exact Wf_set ha (by omega)
    refine ⟨r_post, ?_⟩
    have hz : i.val < (List.zipWith (· + ·) (toPoly a) (toPoly b)).length := by
      simp [toPoly_length]; scalar_tac
    have hx : ((i6.val : ZMod 3329)) = (List.zipWith (· + ·) (toPoly a) (toPoly b))[i.val]'hz := by
      rw [i6_post, ZMod.natCast_mod, i5_post, i2_post, i4_post]
      simp [toPoly, i1_post, i3_post]
    simp only [Spec.polyAdd] at r_post1 ⊢
    rw [r_post1, i7_post, a1_post, toPoly_set, drop_zipWith_set, hx,
      take_set_drop _ _ _ (by rw [toPoly_length]; scalar_tac) hz]
  · rename_i hge
    simp only [N] at hge
    have : i.val = 256 := by scalar_tac
    rw [WP.spec_ok, this, List.take_of_length_le (by rw [toPoly_length]),
      List.drop_eq_nil_of_le (by simp [Spec.polyAdd, toPoly_length]), List.append_nil]
    exact ⟨ha, rfl⟩
termination_by 256 - i.val
decreasing_by scalar_decr_tac

/-- **Main theorem.** On canonical inputs, the Rust `poly_add` returns canonical
    coefficients and computes addition in R_q (FIPS 203 §2.4.4). -/
@[step]
theorem poly_add_spec (a b : Array U16 256#usize) (ha : Wf a) (hb : Wf b) :
    poly_add a b ⦃ r => Wf r ∧ toPoly r = Spec.polyAdd (toPoly a) (toPoly b) ⦄ := by
  unfold poly_add
  step with poly_add_loop_spec a b 0#usize ha hb (by simp) as ⟨r, hr, hr'⟩
  exact ⟨hr, by simpa using hr'⟩

/-- Loop of `poly_sub` (writing into `r`) from index `i` on. -/
@[step]
theorem poly_sub_loop_spec (a b r : Array U16 256#usize) (i : Usize) (ha : Wf a) (hb : Wf b)
    (hr : Wf r) (hi : i.val ≤ 256) :
    poly_sub_loop a b r i ⦃ res =>
      Wf res ∧ toPoly res = (toPoly r).take i.val ++ (Spec.polySub (toPoly a) (toPoly b)).drop i.val ⦄ := by
  unfold poly_sub_loop
  split
  · rename_i hlt
    simp only [N] at hlt
    have hil : i.val < a.val.length := by rw [length_val]; scalar_tac
    have hib : i.val < b.val.length := by rw [length_val]; scalar_tac
    have ha' := Wf_get ha i.val hil
    have hb' := Wf_get hb i.val hib
    have hQ : Q.val = 3329 := by simp [Q]
    step*
    case hr => rw [a1_post]; exact Wf_set hr (by omega)
    refine ⟨res_post, ?_⟩
    have hz : i.val < (List.zipWith (· - ·) (toPoly a) (toPoly b)).length := by
      simp [toPoly_length]; scalar_tac
    have hx : ((i7.val : ZMod 3329)) = (List.zipWith (· - ·) (toPoly a) (toPoly b))[i.val]'hz := by
      rw [i7_post, ZMod.natCast_mod, i6_post, Nat.cast_sub i6_post1, i3_post, i2_post, i5_post]
      simp [toPoly, i1_post, i4_post, Q]
    simp only [Spec.polySub] at res_post1 ⊢
    rw [res_post1, i8_post, a1_post, toPoly_set, hx,
      take_set_drop _ _ _ (by rw [toPoly_length]; scalar_tac) hz]
  · rename_i hge
    simp only [N] at hge
    have : i.val = 256 := by scalar_tac
    rw [WP.spec_ok, this, List.take_of_length_le (by rw [toPoly_length]),
      List.drop_eq_nil_of_le (by simp [Spec.polySub, toPoly_length]), List.append_nil]
    exact ⟨hr, rfl⟩
termination_by 256 - i.val
decreasing_by scalar_decr_tac

/-- **Main theorem.** On canonical inputs, the Rust `poly_sub` returns canonical
    coefficients and computes subtraction in R_q (FIPS 203 §2.4.4). -/
@[step]
theorem poly_sub_spec (a b : Array U16 256#usize) (ha : Wf a) (hb : Wf b) :
    poly_sub a b ⦃ r => Wf r ∧ toPoly r = Spec.polySub (toPoly a) (toPoly b) ⦄ := by
  unfold poly_sub
  have hz : Wf (Array.repeat 256#usize 0#u16) := by
    intro x hx
    rw [Array.repeat_val] at hx
    simp [List.eq_of_mem_replicate hx]
  step with poly_sub_loop_spec a b _ 0#usize ha hb hz (by simp) as ⟨r, hr, hr'⟩
  exact ⟨hr, by simpa using hr'⟩

end qum.ntt
