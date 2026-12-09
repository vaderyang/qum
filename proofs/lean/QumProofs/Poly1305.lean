import QumProofs.Rfc8439Bytes
import QumProofs.Kpke
open Aeneas Aeneas.Std Result

namespace qum.poly1305

abbrev radix : Nat := 17592186044416
abbrev top : Nat := 4398046511104
abbrev p : Nat := 1361129467683753853853498429727072845819

def value (a b c : Nat) := a + radix*b + radix^2*c

/-- Fold the two high coefficients of a three-limb product using B³ ≡ 20.
    The identity is over ℕ before taking any remainders. -/
private theorem product_fold (a b c x y z : Nat) :
    value a b c * value x y z =
      value (a*x + 20*(b*z+c*y)) (a*y+b*x+20*c*z) (a*z+b*y+c*x) +
      p * (4*(b*z+c*y+radix*c*z)) := by
  unfold value
  ring

/-- The low 44-bit carries preserve value. Folding the high 42-bit carry
    subtracts exactly one multiple of 2^130−5. -/
private theorem carry_fold (u v w : Nat) :
    let d := v + u/radix
    let e := w + d/radix
    let lo := u%radix + 5*(e/top)
    value (lo%radix) (d%radix + lo/radix) (e%top) + p*(e/top) = value u v w := by
  dsimp [value, radix, top, p]
  omega

theorem product_mod (a b c x y z : Nat) :
    let d0 := a*x + 20*(b*z+c*y)
    let d1 := a*y+b*x+20*c*z+d0/radix
    let d2 := a*z+b*y+c*x+d1/radix
    let lo := d0%radix+5*(d2/top)
    value (lo%radix) (d1%radix+lo/radix) (d2%top) % p =
      value a b c * value x y z % p := by
  dsimp only
  conv_rhs => rw [product_fold, Nat.add_mul_mod_self_left, ← carry_fold, Nat.add_mul_mod_self_left]

abbrev Limbs := Array U64 3#usize
def limb (h : Limbs) (i : Nat) : Nat := h.val[i]!.val
def intval (h : Limbs) : Nat := value (limb h 0) (limb h 1) (limb h 2)
def Bounded (h : Limbs) : Prop :=
  limb h 0 < radix ∧ limb h 1 < 2*radix ∧ limb h 2 < top

@[step] theorem mask_spec : MASK ⦃ v => v = 17592186044415#u128 ⦄ := by unfold MASK; step*
@[step] theorem top_mask_spec : TOP_MASK ⦃ v => v = 4398046511103#u128 ⦄ := by unfold TOP_MASK; step*

theorem and_mask (x : Nat) : x &&& 17592186044415 = x % radix :=
  Nat.and_two_pow_sub_one_eq_mod x 44

theorem and_top_mask (x : Nat) : x &&& 4398046511103 = x % top :=
  Nat.and_two_pow_sub_one_eq_mod x 42

@[step] theorem limbs_spec (x : U128) : limbs x ⦃ r =>
    intval r = x.val ∧ limb r 0 < radix ∧ limb r 1 < radix ∧ limb r 2 < top ⦄ := by
  unfold limbs
  step*
  subst_vars
  simp_all [limb, intval, value, Array.make_val, UScalar.cast_val_eq, UScalarTy.numBits,
    UScalar.val_and, and_mask, Nat.shiftRight_eq_div_pow, radix, top]
  have := x.hBounds
  simp at *
  omega

end qum.poly1305
