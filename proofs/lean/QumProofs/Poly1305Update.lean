import QumProofs.Poly1305
open Aeneas Aeneas.Std Result

namespace qum.poly1305

@[step] theorem add_digit_spec (limb : U64) (digit : U128)
    (h : limb.val + digit.val < 2^64) :
    add_digit limb digit ⦃ sum => sum.val = limb.val + digit.val ⦄ := by
  have hd : (UScalar.cast .U64 digit).val = digit.val := by
    simp [UScalar.cast_val_eq, UScalarTy.numBits]; omega
  unfold add_digit
  simp only [lift, bind_ok]
  step*

private theorem mul_bound (a b : Nat) (ha : a ≤ 3*radix) (hb : b ≤ radix) :
    a*b ≤ 3*radix*radix := Nat.mul_le_mul ha hb

set_option maxHeartbeats 2400000 in
@[step] theorem update_spec (h r : Limbs) (w : U128) (hh : Bounded h)
    (hx : limb r 0 < radix) (hy : limb r 1 < radix) (hz : limb r 2 < radix) :
    update h r w ⦃ h' => Bounded h' ∧
      intval h' % p = (intval h + w.val + 2^128) * intval r % p ⦄ := by
  let a := limb h 0 + w.val%radix
  let b := limb h 1 + w.val/radix%radix
  let c := limb h 2 + w.val/(radix*radix) + 2^40
  obtain ⟨h0,h1,h2⟩ := hh
  have hw := w.hBounds
  simp at hw
  have ha : a ≤ 3*radix := by dsimp [a, radix] at *; omega
  have hb : b ≤ 3*radix := by dsimp [b, radix] at *; omega
  have hc : c ≤ 3*radix := by dsimp [c, radix, top] at *; omega
  have hval : value a b c = intval h + w.val + 2^128 := by
    dsimp [a,b,c,value,intval,radix]; omega
  have heq := product_mod a b c (limb r 0) (limb r 1) (limb r 2)
  rw [hval] at heq
  have bound (v : Nat) (hv : v ≤ 3*radix) :
      v * limb r 0 ≤ 3*radix*radix ∧ v * limb r 1 ≤ 3*radix*radix ∧
      v * limb r 2 ≤ 3*radix*radix :=
    ⟨mul_bound _ _ hv (by omega), mul_bound _ _ hv (by omega), mul_bound _ _ hv (by omega)⟩
  obtain ⟨ax,ay,az⟩ := bound a ha
  obtain ⟨bx,by',bz⟩ := bound b hb
  obtain ⟨cx,cy,cz⟩ := bound c hc
  clear bound hval
  dsimp [a, b, c, radix, top, p, limb, intval, value] at *
  simp only [getElem!_pos h.val 0 (by simp), getElem!_pos h.val 1 (by simp),
    getElem!_pos h.val 2 (by simp), getElem!_pos r.val 0 (by simp),
    getElem!_pos r.val 1 (by simp), getElem!_pos r.val 2 (by simp)] at *
  have scale (v t : Nat) : v * (20*t) = 20*(v*t) := Nat.mul_left_comm _ _ _
  have fold0 (a b c x y z : Nat) :
      a*x+20*(b*z+c*y) = a*x + 20*(b*z) + 20*(c*y) := by ring
  simp only [fold0, Nat.mul_assoc 20, Nat.add_assoc] at heq
  simp only [Nat.add_assoc] at cx cy cz
  have cast64 (v : U128) (hv : v.val < 2^64) : (UScalar.cast .U64 v).val = v.val := by
    simp [UScalar.cast_val_eq, UScalarTy.numBits]; omega
  unfold update
  simp only [wide.add128]
  step* -grind by simp
  all_goals simp only [UScalar.val_and, Nat.shiftRight_eq_div_pow] at *
  all_goals try
    clear heq
    simp [*, and_mask, radix, Nat.add_assoc, Nat.shiftLeft_eq, U128.size, U128.numBits,
      U128.max, U64.max, U64.numBits, UScalarTy.numBits]
    omega
  all_goals
    have highCarry : i33.val < 2^51 := by
      simp [*, and_mask, radix, Nat.add_assoc, Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
      omega
    have lowDigit : i31.val = d0.val % radix := by simp [i31_post, i1_post, and_mask]
    have w31 := cast64 i31 (by rw [lowDigit]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    have w33 := cast64 i33 (lt_trans highCarry (by decide))
  · rw [i34_post, w33]
    simp [U64.max, U64.numBits, UScalarTy.numBits]; omega
  · rw [i35_post, i32_post, i34_post, w31, w33, lowDigit]
    dsimp [radix]
    simp [U64.max, U64.numBits, UScalarTy.numBits]; omega
  have midDigit : i38.val = d1.val % radix := by simp [i38_post, i1_post, and_mask]
  have w38 := cast64 i38 (by rw [midDigit]; exact lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hlo : low.val < 2^54 := by
    rw [low_post, i35_post, i32_post, i34_post, w31, w33, lowDigit]
    dsimp [radix]
    omega
  have loVal : i37.val = low.val % radix := by simp [i37_post, i36_post, i1_post, and_mask]
  have lo : i37.val < radix := by rw [loVal]; exact Nat.mod_lt _ (by decide)
  have mid : i41.val < 2*radix := by
    rw [i41_post, i39_post, w38, midDigit, i40_post]
    change d1.val % 17592186044416 + low.val / 17592186044416 < 35184372088832
    omega
  have hiVal : i43.val = d2.val % top := by simp [i43_post, i42_post, and_top_mask]
  have hi : i43.val < top := by rw [hiVal]; exact Nat.mod_lt _ (by decide)
  have w43 := cast64 i43 (by dsimp [top] at hi; omega)
  have limb0 : h'.val[0]!.val = i37.val := by
    simp [h'_post, h2_post, h1_post, Array.set_val_eq]
  have limb1 : h'.val[1]!.val = i41.val := by
    simp [h'_post, h2_post, h1_post, Array.set_val_eq]
  have limb2 : h'.val[2]!.val = i43.val := by
    simp [h'_post, h2_post, h1_post, Array.set_val_eq, i44_post, w43]
  constructor
  · simpa only [Bounded, limb, limb0, limb1, limb2] using And.intro lo (And.intro mid hi)
  · rw [limb0, limb1, limb2]
    rw [loVal, hiVal, i41_post, i40_post, low_post, i35_post, i32_post, i34_post, i39_post,
      w31, w33, w38, lowDigit, midDigit]
    simpa [*, and_mask, radix, top, Nat.add_assoc, Nat.shiftLeft_eq, U128.size, U128.numBits,
      UScalarTy.numBits] using heq

end qum.poly1305
