import QumProofs.X25519Bytes
open Aeneas Aeneas.Std Result

namespace qum.x25519

private theorem mask_bit (width : Nat) (hw : 3 ≤ width) (i : Nat) :
    (2^width-8).testBit i = (decide (i < width) && !decide (i < 3)) := by
  change (2^width-((2^3-1)+1)).testBit i = _
  rw [Nat.testBit_two_pow_sub_succ (by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega), Nat.testBit_two_pow_sub_one]

private theorem set_get (l : List U8) (i j : Nat) (v : U8) (hj : j < l.length) :
    (l.set i v)[j]! = if j=i then v else l[j]! := by
  rw [getElem!_pos (l.set i v) j (by simpa using hj), getElem!_pos l j hj]
  split <;> rename_i h
  · subst i; simp
  · rw [List.getElem_set_ne (Ne.symm h)]

private theorem clamp_bits (k : Array U8 32#usize) :
    clamp k ⦃ r => ∀ t < 256, (leBytes (abytes r)).testBit t =
      (RFC7748.decodeScalar25519 (abytes k)).testBit t ⦄ := by
  unfold clamp
  step*
  rw [le_bit _ _ (by omega)]
  change _ = (((leBytes (abytes k) &&& (2^254-8)) ||| 2^254).testBit t)
  rw [Nat.testBit_or, Nat.testBit_and, mask_bit _ (by decide), Nat.testBit_two_pow,
    le_bit _ _ (by omega)]
  have h : t/8 < k.val.length := by simp; omega
  have h0 : 0 < k.val.length := by simp
  have h31 : 31 < k.val.length := by simp
  have first : i = k.val[0]! := by rw [getElem!_pos k.val 0 h0, i_post]
  have last : i2 = k.val[31]! := by
    rw [i2_post, ← getElem!_pos k1.val 31 (by simp), k1_post, Array.set_val_eq, set_get _ _ _ _ h31]
    rfl
  rw [r_post, k1_post, Array.set_val_eq, Array.set_val_eq, set_get _ _ _ _ (by simpa using h),
    set_get _ _ _ _ h]
  change (↑(if t/8=31 then i4 else if t/8=0 then i1 else k.val[t/8]!) : Nat).testBit (t%8) = _
  by_cases lo : t/8 = 0
  · have small : t < 8 := by omega
    simp only [lo, show (0:Nat) ≠ 31 by decide, ite_false, ite_true,
      show t%8 = t by omega, i1_post, UScalar.val_and, first, Nat.testBit_and,
      show t < 254 by omega, decide_true, Bool.true_and, show 254 ≠ t by omega,
      decide_false, Bool.or_false]
    congr 1
    change (2^8-8).testBit t = _
    rw [mask_bit _ (by decide)]; simp [small]
  · by_cases high : t/8 = 31
    · have off : 248 ≤ t := by omega
      simp only [high, ite_true, show t%8 = t-248 by omega, i4_post, UScalar.val_or,
        i3_post, UScalar.val_and, last, Nat.testBit_or, Nat.testBit_and]
      change (_ && (2^7-1).testBit (t-248) || (2^6).testBit (t-248)) = _
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
      by_cases top : t = 255
      · subst t; simp
      · by_cases eq : t = 254
        · subst t; simp
        · simp [show t-248 < 7 by omega, show 6 ≠ t-248 by omega, show t < 254 by omega,
            show ¬t < 3 by omega, Ne.symm eq]
    · simp [high, lo, show t < 254 by omega, show ¬ t < 3 by omega, show 254 ≠ t by omega]

private theorem bytes_bound (l : List U8) : pack 8 (l.map UScalar.val) < 2^(8*l.length) := by
  induction l with
  | nil => decide
  | cons b bs ih =>
    change b.val + 256 * pack 8 (bs.map UScalar.val) < 2^(8*(bs.length+1))
    rw [Nat.mul_add, pow_add]; have := b.hBounds; change b.val < 256 at this; omega

@[step] theorem clamp_spec (k : Array U8 32#usize) :
    clamp k ⦃ r => leBytes (abytes r) = RFC7748.decodeScalar25519 (abytes k) ⦄ := by
  step with clamp_bits k as ⟨r,h⟩
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < 256
  · exact h _ small
  · have bound : leBytes (abytes r) < 2^256 := by
      simpa [leBytes, abytes] using bytes_bound r.val
    rw [Nat.testBit_eq_false_of_lt (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ t)))]
    change false = (((leBytes (abytes k) &&& (2^254-8)) ||| 2^254).testBit t)
    rw [Nat.testBit_or, Nat.testBit_and, mask_bit _ (by decide), Nat.testBit_two_pow]
    simp [show ¬t < 254 by omega, show 254 ≠ t by omega]

end qum.x25519
