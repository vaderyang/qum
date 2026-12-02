import QumProofs.Rfc8439Bytes

namespace RFC8439

theorem le_append (xs ys : Bytes) : le (xs++ys) = le xs + 256^xs.length * le ys := by
  induction xs with
  | nil => simp [le]
  | cons x xs ih => simp [le, ih, Nat.pow_succ]; ring

theorem le_zeros (n : Nat) : le (List.replicate n 0) = 0 := by
  induction n <;> simp_all [List.replicate_succ, le]

theorem le_inj (xs ys : List (BitVec 8)) (hl : xs.length = ys.length)
    (h : le (xs.map BitVec.toNat) = le (ys.map BitVec.toNat)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, le] at h
      have := x.isLt
      have := y.isLt
      congr 1
      · apply BitVec.eq_of_toNat_eq; omega
      · apply ih <;> simp_all; omega

theorem putLE_succ (n x : Nat) : putLE (n+1) x = x%256 :: putLE n (x/256) := by
  simp [putLE, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.pow_succ,
    Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem le_putLE (n x : Nat) : le (putLE n x) = x % 256^n := by
  induction n generalizing x with
  | zero => simp [putLE, le, Nat.mod_one]
  | succ n ih =>
    rw [putLE_succ, le, ih, Nat.pow_succ, Nat.mul_comm (256^n), Nat.mod_mul]

theorem putLE_mod (n x : Nat) : putLE n (x % 256^n) = putLE n x := by
  apply List.ext_getElem
  · simp [putLE]
  · intro i hi hi'
    have h : i < n := by simpa [putLE] using hi
    simp only [putLE, List.getElem_map, List.getElem_range]
    have hd : 256^i * 256 ∣ 256^n := by rw [← Nat.pow_succ]; exact pow_dvd_pow _ h
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x, Nat.mod_mod_of_dvd _ hd]

theorem serialize_le (n : Nat) (x : BitVec (8*n)) :
    x.toLEBytes.map BitVec.toNat = putLE n x.toNat := by
  induction n with
  | zero => simp [BitVec.toLEBytes, putLE]
  | succ n ih =>
    rw [BitVec.toLEBytes, ite_eq_left (by omega), putLE_succ]
    simp only [List.map_cons, BitVec.toNat_setWidth]
    congr 1
    have hx := x.isLt
    have hp : 2^(8*(n+1)) = 2^(8*n)*256 := by rw [Nat.mul_succ, Nat.pow_add]
    rw [hp] at hx
    have h : 8*(n+1)-8 = 8*n := by omega
    rw [congrArg (fun w => ((x >>> 8).setWidth w).toLEBytes.map BitVec.toNat) h]
    specialize ih (((x >>> 8).setWidth (8*n)))
    simpa [h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show x.toNat/256 < 2^(8*n) by omega)] using ih

/-- The loop over AAD or ciphertext implicitly pads its last block to 16 bytes.
    Each call of this recursion contributes a full block's 2^128 term. -/
def paddedAcc (r acc : Nat) (xs : Bytes) : Nat :=
  if xs.isEmpty then acc else
    paddedAcc r (((acc + le (xs.take 16) + 2^128)*r)%prime) (xs.drop 16)
termination_by xs.length
decreasing_by cases xs <;> simp_all

theorem absorb_padded (r acc : Nat) (xs rest : Bytes) :
    absorb r acc (xs ++ pad16 xs ++ rest) = absorb r (paddedAcc r acc xs) rest := by
  rw [paddedAcc]
  split
  · have : xs = [] := by simpa using ‹xs.isEmpty = true›
    subst xs; rfl
  · rename_i hn
    have hpos : xs.length > 0 := by cases xs <;> simp_all
    rw [absorb.eq_def]
    have hne : (xs ++ pad16 xs ++ rest).isEmpty = false := by simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases h : 16 ≤ xs.length
    · have ht : (xs ++ pad16 xs ++ rest).take 16 = xs.take 16 := by
        rw [List.append_assoc, List.take_append_of_le_length h]
      have hd : (xs ++ pad16 xs ++ rest).drop 16 = xs.drop 16 ++ pad16 (xs.drop 16) ++ rest := by
        have he : pad16 (xs.drop 16) = pad16 xs := by simp only [pad16, List.length_drop]; congr 2; omega
        rw [he, List.drop_append_of_le_length (by simp; omega), List.drop_append_of_le_length h]
      rw [ht, hd, absorb_padded, polyStep, List.length_take, Nat.min_eq_left h]
      rfl
    · have hl : (xs ++ pad16 xs).length = 16 := by simp [pad16]; omega
      have ht := List.take_left (l₁ := xs ++ pad16 xs) (l₂ := rest)
      have hd := List.drop_left (l₁ := xs ++ pad16 xs) (l₂ := rest)
      rw [hl] at ht hd
      rw [ht, hd, polyStep, le_append, hl, show le (pad16 xs) = 0 from le_zeros _,
        List.take_of_length_le (by omega), List.drop_of_length_le (by omega), paddedAcc]
      simp
termination_by xs.length
decreasing_by simp; omega

end RFC8439
