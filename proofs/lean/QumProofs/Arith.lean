import Qum.Funs
open Aeneas Aeneas.Std Result

namespace qum.ntt

/-- The multiply-and-shift trick computes floor(a / q) on the whole domain. -/
theorem mul_shift_eq_div (a : Nat) (h : a < 2^26) :
    a * 84552411148 / 2^48 = a / 3329 := by
  omega

@[step]
theorem div_q_spec (a : U32) (h : a.val < 2^26) :
    div_q a ⦃ r => r.val = a.val / 3329 ⦄ := by
  unfold div_q
  step*
  all_goals simp only [div_q.M] at *
  · -- no overflow in a * M: a < 2^26 and M < 2^37
    subst i1_post; simp [U64.max, U64.numBits]; omega
  · subst i1_post
    simp only [UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow] at *
    simp at i2_post
    rw [i3_post, i2_post]
    have ha : a.val % 18446744073709551616 = a.val := Nat.mod_eq_of_lt (by omega)
    rw [ha, mul_shift_eq_div _ h]
    simp only [UScalarTy.numBits]
    omega

@[step]
theorem modq_spec (a : U32) (h : a.val < 2^26) :
    modq a ⦃ r => r.val = a.val % 3329 ⦄ := by
  unfold modq
  step*
  all_goals simp only [Q, U32.max, U32.numBits, UScalar.cast_val_eq, UScalarTy.numBits] at *
  all_goals simp at *
  all_goals omega

/-- Cooley-Tukey butterfly (FIPS 203 Alg. 9, lines 8–10), as an equation in Z_q. -/
@[step]
theorem ct_butterfly_spec (a b z : U16) (ha : a.val < 3329) (hb : b.val < 3329)
    (hz : z.val < 3329) :
    ct_butterfly a b z ⦃ x y =>
      x.val < 3329 ∧ y.val < 3329 ∧
      (x.val : ZMod 3329) = a.val + z.val * b.val ∧
      (y.val : ZMod 3329) = a.val - z.val * b.val ⦄ := by
  unfold ct_butterfly
  step*
  all_goals (subst_vars; simp only [Q, U32.max, U32.numBits, UScalarTy.numBits, U16.cast_U32_val_eq] at *; simp at *)
  all_goals try omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [i6_post, i5_post, i3_post, i2_post, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  · rw [i10_post, ZMod.natCast_mod, i9_post, Nat.cast_sub i9_post1, i8_post, i3_post,
      ZMod.natCast_mod, i2_post]
    push_cast  -- also rewrites (3329 : ZMod 3329) to 0
    ring

/-- Gentleman-Sande butterfly (FIPS 203 Alg. 10, lines 8–10), as an equation in Z_q. -/
@[step]
theorem gs_butterfly_spec (a b z : U16) (ha : a.val < 3329) (hb : b.val < 3329)
    (hz : z.val < 3329) :
    gs_butterfly a b z ⦃ x y =>
      x.val < 3329 ∧ y.val < 3329 ∧
      (x.val : ZMod 3329) = a.val + b.val ∧
      (y.val : ZMod 3329) = z.val * (b.val - a.val) ⦄ := by
  unfold gs_butterfly
  step*
  all_goals (subst_vars; simp only [Q, U32.max, U32.numBits, UScalarTy.numBits, U16.cast_U32_val_eq] at *; simp at *)
  all_goals try omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [i1_post, i_post, ZMod.natCast_mod, Nat.cast_add]
  · rw [i8_post, ZMod.natCast_mod, i7_post, Nat.cast_mul, i5_post, ZMod.natCast_mod, i4_post,
      Nat.cast_sub i4_post1, i3_post]
    push_cast  -- also rewrites (3329 : ZMod 3329) to 0
    ring

/-- Base-case multiplication (FIPS 203 Alg. 12) as an equation in Z_q. -/
@[step]
theorem base_case_spec (a0 a1 b0 b1 γ : U16) (ha0 : a0.val < 3329) (ha1 : a1.val < 3329)
    (hb0 : b0.val < 3329) (hb1 : b1.val < 3329) (hγ : γ.val < 3329) :
    base_case a0 a1 b0 b1 γ ⦃ c0 c1 =>
      c0.val < 3329 ∧ c1.val < 3329 ∧
      (c0.val : ZMod 3329) = a0.val * b0.val + a1.val * b1.val * γ.val ∧
      (c1.val : ZMod 3329) = a0.val * b1.val + a1.val * b0.val ⦄ := by
  unfold base_case
  step*
  all_goals (subst_vars; try simp only [Q, U32.max, U32.numBits, UScalarTy.numBits, U16.cast_U32_val_eq] at *; try simp at *)
  all_goals try omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [i7_post, ZMod.natCast_mod, i6_post, i5_post, i2_post, i_post, i1_post,
      Nat.cast_add, Nat.cast_mul]
  · simp only [i11_post, ZMod.natCast_mod, i10_post, i8_post, i9_post, Nat.cast_add,
      Nat.cast_mul]

end qum.ntt
