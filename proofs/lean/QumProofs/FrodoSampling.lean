import QumProofs.FrodoArithmetic

open Aeneas Aeneas.Std Result

namespace qum.frodokem

private theorem thresholds_eq : CDF.val.map (·.val) = FrodoSpec.thresholds := by
  unfold CDF FrodoSpec.thresholds
  decide

private theorem shift_borrow (threshold t : U16)
    (hc : threshold.val < 32768) (ht : t.val < 32768) :
    (core.num.U16.wrapping_sub threshold t).val >>> 15 =
      if threshold.val < t.val then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, core.num.U16.wrapping_sub_val_eq]
  simp only [UScalar.size_def, UScalarTy.numBits]
  split <;> omega

private theorem sample_count_loop (t magnitude : U16) (i : Usize) (ht : t.val < 32768) :
    sample_word_loop t magnitude i ⦃ result => result.val =
      (magnitude.val +
        ((FrodoSpec.thresholds.drop i.val).filter (fun threshold => threshold < t.val)).length) %
        FrodoSpec.q ⦄ := by
  have hl : Slice.len CDF.to_slice = 6#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.to_slice]
  unfold sample_word_loop
  simp only [lift, bind_ok, hl]
  split
  · rename_i hlt
    have hi : i.val < FrodoSpec.thresholds.length := by
      simp [FrodoSpec.thresholds]
      exact hlt
    step as ⟨threshold, hThreshold⟩
    have hVal : threshold.val = FrodoSpec.thresholds[i.val] := by
      calc
        threshold.val = (CDF.val.map (·.val))[i.val]! := by
          rw [getElem!_pos _ _ (by simpa using hlt), List.getElem_map, hThreshold]
        _ = FrodoSpec.thresholds[i.val] := by
          rw [thresholds_eq, getElem!_pos FrodoSpec.thresholds _ hi]
    have hc : threshold.val < 32768 := by
      have hm := List.getElem_mem (l := FrodoSpec.thresholds) hi
      rw [← hVal] at hm
      simp [FrodoSpec.thresholds] at hm
      omega
    simp only [primitives.ct_barrier, bind_ok]
    step as ⟨bit, hBit, _⟩
    step as ⟨next, hNext⟩
    step with sample_count_loop t (core.num.U16.wrapping_add magnitude bit) next ht as ⟨r, hr⟩
    rw [hr, hNext, core.num.U16.wrapping_add_val_eq]
    simp only [UScalar.size_def, UScalarTy.numBits, FrodoSpec.q, show 2^16 = 65536 by decide]
    rw [hBit, shift_borrow threshold t hc ht, hVal,
      Nat.mod_add_mod, List.drop_eq_getElem_cons hi]
    by_cases h : FrodoSpec.thresholds[i.val] < t.val <;>
      simp [h, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by simp [FrodoSpec.thresholds]; exact Nat.le_of_not_gt hge)]
    simp [FrodoSpec.q, Nat.mod_eq_of_lt (show magnitude.val < 65536 from magnitude.hBounds)]
termination_by 6 - i.val
decreasing_by scalar_decr_tac

private theorem apply_sign (magnitude bit : U16) (hbit : bit.val < 2) :
    let sign := core.num.U16.wrapping_sub 0#u16 bit
    (core.num.U16.wrapping_sub (magnitude ^^^ sign) sign).val =
      FrodoSpec.signed magnitude.val bit.val := by
  have h0 : bit.val = 0 ∨ bit.val = 1 := by omega
  rcases h0 with h | h
  · have he : bit = 0#u16 := UScalar.eq_of_val_eq h
    subst bit
    have hz : core.num.U16.wrapping_sub 0#u16 0#u16 = 0#u16 := by decide
    have hx : magnitude ^^^ 0#u16 = magnitude := by
      apply U16.bv_eq_imp_eq
      simp
    simp [hz, hx, FrodoSpec.signed]
  · have he : bit = 1#u16 := UScalar.eq_of_val_eq h
    subst bit
    have hs : core.num.U16.wrapping_sub 0#u16 1#u16 = 65535#u16 := by decide
    have hneg : core.num.U16.wrapping_sub (magnitude ^^^ 65535#u16) 65535#u16 =
        core.num.U16.wrapping_sub 0#u16 magnitude := by
      apply U16.bv_eq_imp_eq
      simp only [core.num.U16.wrapping_sub_bv_eq]
      change (magnitude.bv ^^^ 65535#16) - 65535#16 = 0#16 - magnitude.bv
      rw [show 65535#16 = BitVec.allOnes 16 by decide, BitVec.xor_allOnes,
        BitVec.not_eq_neg_add, BitVec.sub_sub,
        show 1#16 + BitVec.allOnes 16 = 0#16 by decide]
      simp
    simp only [hs, hneg, FrodoSpec.signed, show (1#u16).val = 1 by rfl, one_ne_zero,
      ↓reduceIte, core.num.U16.wrapping_sub_val_eq, UScalar.size_def, UScalarTy.numBits,
      show (0#u16).val = 0 by rfl, Nat.zero_add, FrodoSpec.q]
    rfl

/-- Every input word refines the draft's strict CDF count and signed sample. -/
theorem sample_word_spec (random : U16) :
    sample_word random ⦃ r => r.val = FrodoSpec.sample random.val ⦄ := by
  unfold sample_word
  step as ⟨t, hT, _⟩
  have ht : t.val = random.val / 2 := by simpa [Nat.shiftRight_eq_div_pow] using hT
  have hr : random.val < 65536 := random.hBounds
  step with sample_count_loop t 0#u16 0#usize (by omega) as ⟨m, hm⟩
  step as ⟨bit, hBit, _⟩
  step as ⟨sign, hSign⟩
  step as ⟨value, hValue, _⟩
  have hSignBit : bit.val = random.val % 2 := by
    rw [hBit, UScalar.val_and, show (1#u16).val = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hM : m.val = FrodoSpec.magnitude (random.val / 2) := by
    have hSize : FrodoSpec.magnitude (random.val / 2) ≤ 6 := by
      unfold FrodoSpec.magnitude
      exact List.length_filter_le ..
    have hMod : m.val = FrodoSpec.magnitude (random.val / 2) % 65536 := by
      simpa [FrodoSpec.magnitude, FrodoSpec.q, ht] using hm
    exact hMod.trans (Nat.mod_eq_of_lt (by omega))
  rw [show value = m ^^^ sign from UScalar.eq_of_val_eq hValue, hSign]
  rw [apply_sign m bit (by omega), hM, hSignBit]
  rfl

end qum.frodokem
