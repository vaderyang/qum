import QumProofs.MldsaNtt

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Coefficients Canonical toPoly)

def inBound (bound : Nat) (x : Nat) : Bool :=
  decide ((Fips204.centeredMod Fips204.q x).natAbs < bound)

private theorem norm_loop (a : Coefficients) (bound acc : U32) (j : Usize)
    (ha : Canonical a) (hb : bound.val ≤ Fips204.q) :
    norm_bad_loop a bound acc j ⦃ result => result.val =
      if (a.val.drop j.val).all (fun x => inBound bound.val x.val) then acc.val else acc.val ||| 1 ⦄ := by
  unfold norm_bad_loop
  split
  · rename_i hj
    simp only [arith.N] at hj
    have hi : j.val < a.val.length := by scalar_tac
    step as ⟨x,hx⟩
    have hX : x.val < Fips204.q := by rw [hx]; exact ha _ (List.getElem_mem hi)
    step with arith.outside_bound_spec x bound hX hb as ⟨bad,hBad⟩
    step as ⟨next,hNext,_⟩
    step as ⟨k,hK⟩
    step with norm_loop a bound next k ha hb as ⟨result,hResult⟩
    rw [hResult,hK,hNext,UScalar.val_or,hBad, List.drop_eq_getElem_cons hi, ← hx]
    by_cases h : (Fips204.centeredMod Fips204.q x.val).natAbs < bound.val
    · simp [inBound,h]
    · cases he : (List.drop (j.val+1) a.val).all (fun x => inBound bound.val x.val) <;>
        simp [inBound,h,he,Nat.or_assoc]
  · rename_i hge
    simp only [arith.N] at hge
    have he : a.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [he]
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

/-- The full scan computes the strict infinity-norm test used by Algorithms 7 and 8. -/
theorem norm_bad_spec (a : Coefficients) (bound : U32) (ha : Canonical a)
    (hb : bound.val ≤ Fips204.q) :
    norm_bad a bound ⦃ result => result.val =
      if (toPoly a).all (inBound bound.val) then 0 else 1 ⦄ := by
  unfold norm_bad
  step with norm_loop a bound 0#u32 0#usize ha hb as ⟨res,h⟩
  simpa [toPoly, Function.comp_def] using h

private theorem high_bits_loop_spec (w out : Coefficients) (gamma : U32) (j : Usize)
    (hw : Canonical w) (hg : gamma = 95232#u32 ∨ gamma = 261888#u32) :
    high_bits_poly_loop w gamma out j ⦃ result =>
      ∀ k < 256, (toPoly result)[k]! =
        if k < j.val then (toPoly out)[k]! else Fips204.highBits gamma.val (toPoly w)[k]! ⦄ := by
  unfold high_bits_poly_loop
  split
  · rename_i hj
    simp only [arith.N] at hj
    have hi : j.val < w.val.length := by scalar_tac
    step as ⟨x,hx⟩
    have hX : x.val < Fips204.q := by rw [hx]; exact hw _ (List.getElem_mem hi)
    step with arith.high_bits_spec x gamma hX hg as ⟨h,hVal⟩
    step as ⟨dst,hDst⟩
    step as ⟨next,hNext⟩
    step with high_bits_loop_spec w dst gamma next hw hg as ⟨result,hResult⟩
    rename_i k hk
    rw [hResult k hk,hDst,arith.poly_set,hNext]
    by_cases he : k = j.val
    · subst k
      rw [_root_.Array.getElem!_set!_self _ _ _ (by simpa using hi),
        arith.poly_get w _ hi, ← hx]
      simp [hVal]
    · rw [_root_.Array.getElem!_set!_ne _ _ _ _ (Ne.symm he)]
      simp [show k < j.val+1 ↔ k < j.val by omega]
  · rename_i hge
    simp only [arith.N] at hge
    simp only [WP.spec_ok]
    intro k hk
    simp [show k < j.val by scalar_tac]
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

/-- Compute the high bits of the commitment polynomial coefficient by coefficient. -/
theorem high_bits_poly_spec (w out : Coefficients) (gamma : U32)
    (hw : Canonical w) (hg : gamma = 95232#u32 ∨ gamma = 261888#u32) :
    high_bits_poly w gamma out ⦃ result =>
      toPoly result = (toPoly w).map (Fips204.highBits gamma.val) ⦄ := by
  unfold high_bits_poly
  step with high_bits_loop_spec w out gamma 0#usize hw hg as ⟨result,h⟩
  apply _root_.Array.ext
  · simp
  · intro k h1 h2
    have hk : k < 256 := by simpa using h1
    have hk' : k < (toPoly w).size := by simpa using hk
    rw [← getElem!_pos (toPoly result) k h1, _root_.Array.getElem_map,
      ← getElem!_pos (toPoly w) k hk']
    simpa using h _ hk

end qum.mldsa
