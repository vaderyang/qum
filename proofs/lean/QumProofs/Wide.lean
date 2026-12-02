import Qum.Funs
import Mathlib.Tactic.LinearCombination

open Aeneas Aeneas.Std Result

namespace qum.wide

local notation "B" => (2^32 : Nat)

private theorem unpack (x : Nat) :
    x = x % B + (x / B % B) * B + (x / 2^64 % B) * 2^64 + (x / 2^96) * 2^96 := by
  have e0 := Nat.mod_add_div x B
  have e1 := Nat.mod_add_div (x / B) B
  have e2 := Nat.mod_add_div (x / 2^64) B
  rw [Nat.div_div_eq_div_mul] at e1 e2
  linear_combination -e0 - B * e1 - (2^64 : Nat) * e2

private theorem packed_mod (x factor : Nat) (hf : 0 < factor) (h : B * factor ≤ 2^128) :
    (x % B * factor) % 2^128 = x % B * factor :=
  Nat.mod_eq_of_lt ((Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x (by decide)) hf).trans_le h)

/-- The RV32 word sums compute addition modulo 2^128. The checked call
    sites already establish that their mathematical sums fit in 128 bits. -/
theorem wrapping_add128_words_spec (a b : U128) :
    wrapping_add128_words a b ⦃ out => out = core.num.U128.wrapping_add a b ⦄ := by
  unfold wrapping_add128_words
  step*
  apply UScalar.eq_of_val_eq
  have ha : a.val < 2^128 := a.hBounds
  have hb : b.val < 2^128 := b.hBounds
  have ha3 : a.val / 2^96 < B := by omega
  have hb3 : b.val / 2^96 < B := by omega
  have h0 : w0.val = a.val % B + b.val % B := by
    simp [w0_post, i1_post, i3_post, i_post, i2_post, UScalarTy.numBits]
  have h1 : w1.val = a.val / B % B + b.val / B % B + w0.val / B := by
    simp [w1_post, i10_post, i11_post, i6_post, i9_post, i5_post, i8_post, i4_post, i7_post,
      UScalarTy.numBits, Nat.shiftRight_eq_div_pow]
  have h2 : w2.val = a.val / 2^64 % B + b.val / 2^64 % B + w1.val / B := by
    simp [w2_post, i18_post, i19_post, i14_post, i17_post, i13_post, i16_post, i12_post, i15_post,
      UScalarTy.numBits, Nat.shiftRight_eq_div_pow]
  have h3 : w3.val = a.val / 2^96 + b.val / 2^96 + w2.val / B := by
    simp [w3_post, i26_post, i27_post, i22_post, i25_post, i21_post, i24_post, i20_post, i23_post,
      UScalarTy.numBits, Nat.shiftRight_eq_div_pow]
    change a.val / 2^96 % B + b.val / 2^96 % B = a.val / 2^96 + b.val / 2^96
    rw [Nat.mod_eq_of_lt ha3, Nat.mod_eq_of_lt hb3]
  have hpack : out.val = w0.val % B + (w1.val % B) * B + (w2.val % B) * 2^64 + (w3.val % B) * 2^96 := by
    simp [out_post, i37_post, i33_post, i29_post, i28_post, i32_post, i31_post, i30_post,
      i36_post, i35_post, i34_post, i40_post, i39_post, i38_post,
      U128.size, U128.numBits, UScalarTy.numBits, Nat.shiftLeft_eq]
    change w0.val % B + (w1.val % B * B) % 2^128 +
      (w2.val % B * 2^64) % 2^128 + (w3.val % B * 2^96) % 2^128 =
      w0.val % B + w1.val % B * B + w2.val % B * 2^64 + w3.val % B * 2^96
    rw [packed_mod w1.val B (by decide) (by decide),
        packed_mod w2.val (2^64) (by decide) (by decide),
        packed_mod w3.val (2^96) (by decide) (by decide)]
  have hsum : out.val + (w3.val / B) * 2^128 = a.val + b.val := by
    have e0 := Nat.mod_add_div w0.val B
    have e1 := Nat.mod_add_div w1.val B
    have e2 := Nat.mod_add_div w2.val B
    have e3 := Nat.mod_add_div w3.val B
    linear_combination hpack - unpack a.val - unpack b.val + e0 + h0 +
      B * (e1 + h1) + (2^64 : Nat) * (e2 + h2) + (2^96 : Nat) * (e3 + h3)
  rw [core.num.U128.wrapping_add_val_eq, ← hsum]
  simp [U128.size, U128.numBits, UScalarTy.numBits]

end qum.wide
