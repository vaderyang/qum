import Qum.Funs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

namespace qum.x25519

abbrev Fe := Array U64 5#usize
abbrev radix : Nat := 2251799813685248
abbrev prime : Nat := 2^255 - 19
abbrev F := ZMod prime

def limb (x : Fe) (i : Nat) := x.val[i]!.val

/-- Only limb 1 can retain a carry after folding at bit 255. -/
def Bounded (x : Fe) : Prop :=
  limb x 0 < radix ∧ limb x 1 < radix + 2^20 ∧ limb x 2 < radix ∧
  limb x 3 < radix ∧ limb x 4 < radix

def wide (a b c d e : Nat) : Nat := a + radix*(b + radix*(c + radix*(d + radix*e)))
def integer (x : Fe) := wide (limb x 0) (limb x 1) (limb x 2) (limb x 3) (limb x 4)
def repr (x : Fe) : F := integer x

private theorem radix_mask_eq : RADIX_MASK = ok 2251799813685247#u128 := by
  unfold RADIX_MASK
  rw [show (1#u128 <<< 51#i32) = ok 2251799813685248#u128 by rfl, bind_ok]
  rfl
private theorem b_eq : B = ok 2251799813685248#u64 := by unfold B; rfl
private theorem limb_mask_eq : LIMB_MASK = ok 2251799813685247#u64 := by
  unfold LIMB_MASK
  rw [b_eq, bind_ok]
  rfl

private theorem and_radix (x : Nat) : x &&& 2251799813685247 = x % 2251799813685248 :=
  Nat.and_two_pow_sub_one_eq_mod x 51

-- The wrap at bit 255 subtracts precisely p times the final carry.
private theorem carry_identity (a b c d e : Nat) :
    let b' := b + a / radix
    let c' := c + b' / radix
    let d' := d + c' / radix
    let e' := e + d' / radix
    let a' := a % radix + 19*(e'/radix)
    wide (a'%radix) (b'%radix + a'/radix) (c'%radix) (d'%radix) (e'%radix)
      + prime*(e'/radix) = wide a b c d e := by
  dsimp [wide, prime, radix]
  omega

@[step] theorem carry_spec (a b c d e : U128)
    (ha : a.val < 2^115) (hb : b.val < 2^115) (hc : c.val < 2^115)
    (hd : d.val < 2^115) (he : e.val < 2^115) :
    carry a b c d e ⦃ r => Bounded r ∧ repr r = (wide a.val b.val c.val d.val e.val : Nat) ⦄ := by
  unfold carry
  simp only [wide.add128]
  rw [radix_mask_eq]
  step*
  change (i9.val < radix ∧ i13.val < radix + 2^20 ∧ i15.val < radix ∧
    i17.val < radix ∧ i19.val < radix) ∧
    ((wide i9.val i13.val i15.val i17.val i19.val : Nat) : F) = _
  subst_vars
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_and, Nat.shiftRight_eq_div_pow,
    show (2251799813685247#u128).val = 2251799813685247 by decide, and_radix] at *
  constructor
  · dsimp only [radix]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have h := carry_identity a.val b.val c.val d.val e.val
    dsimp only at h
    rw [← h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    dsimp only [radix]
    congr 2 <;> omega

private theorem idx_eq (x : Fe) (i : Usize) (hi : i.val < 5) :
    x.index_usize i = ok x.val[i.val]! := by
  have hb : i.val < x.val.length := by simpa using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hb, getElem!_pos x.val i.val hb]

@[step] theorem product_spec (a b : U64) (ha : a.val < 2^52) (hb : b.val < 2^52) :
    product a b ⦃ r => r.val = a.val*b.val ∧ r.val < 2^104 ⦄ := by
  have h := Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide : 0 < 2^52)
  unfold product
  step*

private theorem folded_product (a b c d e f g h i j : Nat) :
    ((wide (a*f + 19*(b*j+c*i+d*h+e*g)) (a*g+b*f + 19*(c*j+d*i+e*h))
      (a*h+b*g+c*f + 19*(d*j+e*i)) (a*i+b*h+c*g+d*f+19*(e*j))
      (a*j+b*i+c*h+d*g+e*f) : Nat) : F) = (wide a b c d e : F) * (wide f g h i j : F) := by
  have eq : wide a b c d e * wide f g h i j =
      wide (a*f + 19*(b*j+c*i+d*h+e*g)) (a*g+b*f + 19*(c*j+d*i+e*h))
        (a*h+b*g+c*f + 19*(d*j+e*i)) (a*i+b*h+c*g+d*f+19*(e*j)) (a*j+b*i+c*h+d*g+e*f) +
      prime * wide (b*j+c*i+d*h+e*g) (c*j+d*i+e*h) (d*j+e*i) (e*j) 0 := by
    dsimp [wide, prime, radix]
    ring
  rw [← Nat.cast_mul, eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private theorem limb_bounds {x : Fe} (hx : Bounded x) :
    x.val[0]!.val < radix ∧ x.val[1]!.val < radix + 2^20 ∧ x.val[2]!.val < radix ∧
    x.val[3]!.val < radix ∧ x.val[4]!.val < radix := hx

set_option maxHeartbeats 2000000 in
@[step] theorem mul_spec (x y : Fe) (hx : Bounded x) (hy : Bounded y) :
    mul x y ⦃ r => Bounded r ∧ repr r = repr x * repr y ⦄ := by
  obtain ⟨xa,xb,xc,xd,xe⟩ := limb_bounds hx
  obtain ⟨ya,yb,yc,yd,ye⟩ := limb_bounds hy
  unfold mul
  simp only [wide.add128]
  simp (disch := decide) only [idx_eq, bind_ok]
  step*
  refine ⟨by assumption, ?_⟩
  rw [r_post1]
  simp only [*]
  apply folded_product

@[step] theorem square_spec (x : Fe) (hx : Bounded x) :
    square x ⦃ r => Bounded r ∧ repr r = repr x ^ 2 ⦄ := by
  simpa [square, pow_two] using mul_spec x x hx hx

@[step] theorem add_spec (x y : Fe) (hx : Bounded x) (hy : Bounded y) :
    add x y ⦃ r => Bounded r ∧ repr r = repr x + repr y ⦄ := by
  obtain ⟨xa,xb,xc,xd,xe⟩ := limb_bounds hx
  obtain ⟨ya,yb,yc,yd,ye⟩ := limb_bounds hy
  unfold add
  simp (disch := decide) only [idx_eq, bind_ok]
  step*
  refine ⟨r_post, ?_⟩
  rw [r_post1, repr, repr, ← Nat.cast_add]
  congr 1
  subst_vars
  simp only [integer, limb, wide, UScalar.cast_val_eq, UScalarTy.numBits]
  dsimp only [radix] at *
  omega

@[step] theorem sub_spec (x y : Fe) (hx : Bounded x) (hy : Bounded y) :
    sub x y ⦃ r => Bounded r ∧ repr r = repr x - repr y ⦄ := by
  obtain ⟨xa,xb,xc,xd,xe⟩ := limb_bounds hx
  obtain ⟨ya,yb,yc,yd,ye⟩ := limb_bounds hy
  unfold sub
  simp (disch := decide) only [b_eq, idx_eq, bind_ok]
  step*
  refine ⟨r_post, ?_⟩
  apply eq_sub_iff_add_eq.mpr
  rw [r_post1, repr, repr, ← Nat.cast_add]
  have eq : wide i7.val i12.val i17.val i22.val i27.val + integer y = integer x + 2 * prime := by
    subst_vars
    simp only [integer, limb, wide, UScalar.cast_val_eq, UScalarTy.numBits, prime, radix] at *
    omega
  rw [eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

private theorem ripple (a b c d e t : Nat) :
    let a' := a+t
    let b' := b+a'/radix
    let c' := c+b'/radix
    let d' := d+c'/radix
    let e' := e+d'/radix
    e'/radix = (wide a b c d e + t) / 2^255 ∧
    wide (a'%radix) (b'%radix) (c'%radix) (d'%radix) (e'%radix) =
      (wide a b c d e + t) % 2^255 := by
  dsimp only
  generalize ha : a+t = a'
  generalize hb : b+a'/radix = b'
  generalize hc : c+b'/radix = c'
  generalize hd : d+c'/radix = d'
  generalize he : e+d'/radix = e'
  have eq : wide a b c d e + t = wide (a'%radix) (b'%radix) (c'%radix) (d'%radix) (e'%radix)
      + 2^255*(e'/radix) := by dsimp [radix, wide] at *; omega
  have lt : wide (a'%radix) (b'%radix) (c'%radix) (d'%radix) (e'%radix) < 2^255 := by
    dsimp [wide, radix]; omega
  rw [eq, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
    Nat.div_eq_of_lt lt, Nat.zero_add]
  exact ⟨rfl,rfl⟩

/-- The canonicalizer returns tight limbs encoding the least residue. -/
@[step] theorem canonical_spec (x : Fe) (hx : Bounded x) :
    canonical x ⦃ r => (∀ i < 5, limb r i < radix) ∧ integer r = integer x % prime ⦄ := by
  obtain ⟨xa,xb,xc,xd,xe⟩ := limb_bounds hx
  unfold canonical
  simp (disch := decide) only [idx_eq, limb_mask_eq, bind_ok]
  step*
  simp only [UScalar.val_and, Nat.shiftRight_eq_div_pow,
    show (2251799813685247#u64).val = 2251799813685247 by decide, and_radix] at *
  constructor
  · intro k hk
    interval_cases k <;> simp only [limb, Array.make_val, List.getElem!_cons_zero,
      List.getElem!_cons_succ] <;> dsimp only [radix] <;> omega
  · let a := limb x 0
    let b := limb x 1
    let c := limb x 2
    let d := limb x 3
    let e := limb x 4
    have hq : q4.val = (integer x + 19) / 2^255 := by
      simpa only [*, radix, a, b, c, d, e, integer, limb] using (ripple a b c d e 19).1
    have h : wide i11.val i12.val i13.val i14.val i15.val =
        (integer x + 19*q4.val) % 2^255 := by
      simp only [*]
      exact (ripple a b c d e _).2
    change wide i11.val i12.val i13.val i14.val i15.val = _
    rw [h]
    have hv : integer x < 2*prime := by dsimp [integer, limb, wide, prime, radix] at *; omega
    dsimp only [prime] at *
    by_cases hlt : integer x < 2^255-19 <;> omega

end qum.x25519
