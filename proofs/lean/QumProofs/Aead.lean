import QumProofs.Rfc8439
import QumProofs.Stream

namespace RFC8439

@[simp] theorem crypt_length (k n : Bytes) (ctr : Nat) (m : Bytes) :
    (crypt k n ctr m).length = m.length := by
  rw [crypt]
  split
  · simp_all
  · simp only [List.length_append, xorBlock, List.length_mapIdx, List.length_take,
      crypt_length k n (ctr+1) (m.drop 64), List.length_drop]
    omega
termination_by m.length
decreasing_by cases m <;> simp_all

private theorem xor_twice (s m : Bytes) : xorBlock s (xorBlock s m) = m := by
  apply List.ext_getElem
  · simp [xorBlock]
  · intro i h₁ h₂
    simp [xorBlock]

theorem crypt_twice (k n : Bytes) (ctr : Nat) (m : Bytes) :
    crypt k n ctr (crypt k n ctr m) = m := by
  rw [crypt.eq_def k n ctr m]
  split
  · have : m = [] := by simpa using ‹m.isEmpty = true›
    subst m; rw [crypt]; rfl
  · rename_i h
    let x := xorBlock (block k n ctr) (m.take 64)
    let y := crypt k n (ctr+1) (m.drop 64)
    have hx : x.length = min 64 m.length := by simp [x, xorBlock]
    have hy : y.length = m.length - 64 := by simp [y]
    have hm : 0 < m.length := by cases m <;> simp_all
    have hne : (x ++ y).isEmpty = false := by
      apply List.isEmpty_eq_false_iff.mpr
      intro he
      have := congrArg List.length he
      simp only [List.length_append, List.length_nil] at this
      omega
    have ht : (x ++ y).take 64 = x := by
      by_cases hl : m.length < 64
      · have : y = [] := List.length_eq_zero_iff.mp (by omega)
        simp [this, List.take_of_length_le (show x.length ≤ 64 by omega)]
      · rw [← show x.length = 64 by omega, List.take_left]
    have hd : (x ++ y).drop 64 = y := by
      by_cases hl : m.length < 64
      · have : y = [] := List.length_eq_zero_iff.mp (by omega)
        simp [this, List.drop_of_length_le (show x.length ≤ 64 by omega)]
      · rw [← show x.length = 64 by omega, List.drop_left]
    change crypt k n ctr (x ++ y) = m
    rw [crypt, hne]
    simp only [Bool.false_eq_true, ↓reduceIte, ht, hd, x, y, xor_twice,
      crypt_twice k n (ctr+1) (m.drop 64), List.take_append_drop]
termination_by m.length
decreasing_by cases m <;> simp_all

def aead : Spec.AeadPrims := ⟨sealAEAD, openAEAD⟩

@[simp] theorem tag_length (k n a c : Bytes) : (tag k n a c).length = 16 := by
  simp [tag, poly1305, putLE]

theorem aeadCorrect : Spec.AeadCorrect aead := by
  constructor
  · intro k n a m
    change openAEAD k n a (sealAEAD k n a m) = some m
    unfold openAEAD sealAEAD
    generalize he : crypt k n 1 m = c
    simp only [List.length_append, tag_length, Nat.add_sub_cancel, List.take_left, List.drop_left,
      beq_self_eq_true, Bool.and_true, decide_eq_true (show c.length + 16 ≥ 16 by omega), ↓reduceIte]
    rw [← he, crypt_twice]
  · intro k n a m
    simp [aead, sealAEAD]

theorem open_length (k n a c m : Bytes) (h : openAEAD k n a c = some m) :
    m.length + 16 = c.length := by
  unfold openAEAD at h
  dsimp only at h
  split at h
  · rename_i ht
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [← h, crypt_length, List.length_take]; omega
  · contradiction

end RFC8439
