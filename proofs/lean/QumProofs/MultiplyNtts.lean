import QumProofs.Ntt
open Aeneas Aeneas.Std Result

namespace qum.ntt

/-- The GAMMAS table is ζ^(2·BitRev7(i)+1) (FIPS 203 Alg. 11), checked by
    kernel computation. -/
theorem gammas_spec : ∀ i < 128,
    (GAMMAS.val[i]!).val < 3329 ∧ ((GAMMAS.val[i]!).val : ZMod 3329) = Spec.gamma i := by
  unfold GAMMAS
  decide +kernel

theorem gammas_length : GAMMAS.val.length = 128 := by
  have h := GAMMAS.property
  simp

theorem gamma_get (i : Nat) (h : i < 128) :
    (GAMMAS.val[i]'(by rw [gammas_length]; exact h)).val < 3329 ∧
    ((GAMMAS.val[i]'(by rw [gammas_length]; exact h)).val : ZMod 3329) = Spec.gamma i := by
  have := gammas_spec i h
  simpa [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < GAMMAS.val.length by rw [gammas_length]; exact h)] using this

/-- Loop of `multiply_ntts` (FIPS 203 Alg. 11) from index `i` on. -/
@[step]
theorem multiply_ntts_loop_spec (f g h : Array U16 256#usize) (i : Usize)
    (hf : Wf f) (hg : Wf g) (hh : Wf h) (hi : i.val ≤ 128) :
    multiply_ntts_loop f g h i ⦃ r =>
      Wf r ∧ toPoly r = (List.range' i.val (128 - i.val)).foldl
        (Spec.multiplyStep (toPoly f) (toPoly g)) (toPoly h) ⦄ := by
  unfold multiply_ntts_loop
  split
  · rename_i hlt
    have hi128 : i.val < 128 := by scalar_tac
    have hfl := length_val f
    have hgl := length_val g
    obtain ⟨hγ1, hγ2⟩ := gamma_get i.val hi128
    have hf0 := Wf_get hf (2 * i.val) (by omega)
    have hf1 := Wf_get hf (2 * i.val + 1) (by omega)
    have hg0 := Wf_get hg (2 * i.val) (by omega)
    have hg1 := Wf_get hg (2 * i.val + 1) (by omega)
    step*
    case hh => rw [a_post, h1_post]; exact Wf_set (Wf_set hh c0_post) c0_post1
    refine ⟨r_post, ?_⟩
    have hstep : toPoly a = Spec.multiplyStep (toPoly f) (toPoly g) (toPoly h) i.val := by
      unfold Spec.multiplyStep Spec.baseCaseMultiply
      dsimp only
      rw [a_post, h1_post, toPoly_set, toPoly_set, i9_post, i1_post,
        toPoly_get f (2 * i.val) (by omega), toPoly_get f (2 * i.val + 1) (by omega),
        toPoly_get g (2 * i.val) (by omega), toPoly_get g (2 * i.val + 1) (by omega),
        c0_post2, c0_post3]
      simp only [i2_post, i4_post, i5_post, i7_post, i8_post, i3_post, i6_post, i1_post, hγ2]
    have hn : 128 - i.val = (128 - i10.val) + 1 := by scalar_tac
    rw [r_post1, hn, List.range'_succ, List.foldl_cons, hstep, i10_post]
  · rename_i hge
    have : i.val = 128 := by scalar_tac
    simp [this, hh]
termination_by 128 - i.val
decreasing_by scalar_decr_tac

/-- **Main theorem.** On canonical inputs, the Rust `multiply_ntts`
    (src/ntt.rs) terminates without panicking, returns canonical coefficients,
    and computes exactly FIPS 203 Algorithms 11/12 over Z_q. -/
@[step]
theorem multiply_ntts_spec (f g : Array U16 256#usize) (hf : Wf f) (hg : Wf g) :
    multiply_ntts f g ⦃ r => Wf r ∧ toPoly r = Spec.multiplyNTTs (toPoly f) (toPoly g) ⦄ := by
  unfold multiply_ntts
  have hz : Wf (Array.repeat 256#usize 0#u16) := by
    intro x hx
    rw [Array.repeat_val] at hx
    simp [List.eq_of_mem_replicate hx]
  step with multiply_ntts_loop_spec f g _ 0#usize hf hg hz (by simp) as ⟨r, hr, hr'⟩
  refine ⟨hr, ?_⟩
  have hz' : toPoly (Array.repeat 256#usize 0#u16) = List.replicate 256 0 := by
    unfold toPoly
    rw [Array.repeat_val, List.map_replicate]
    congr 1
  rw [hr', hz']
  unfold Spec.multiplyNTTs
  rw [List.range_eq_range']

end qum.ntt
