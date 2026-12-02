import QumProofs.FrodoProducts

open Aeneas Aeneas.Std Result

namespace qum.frodokem

private def encodedSum (message : Slice U8) (product : Square) (i j : Nat) : Nat :=
  (coefficient product i j + FrodoSpec.encodeNibble
    (if j % 2 = 0 then (bvals message)[4*i+j/2]! else (bvals message)[4*i+j/2]! / 16)) % FrodoSpec.q

private theorem add_encoding_row (message : Slice U8) (product : Square) (i j : Usize)
    (hi : i.val < 8) (hlen : message.length = 32) :
    add_encoding_loop0_loop0 message product i j ⦃ out =>
      ∀ a < 8, ∀ b < 8, coefficient out a b =
        if a = i.val ∧ j.val ≤ b/2 then encodedSum message product a b
        else coefficient product a b ⦄ := by
  have hWidth : WIDTH.val = 8 := by simp [WIDTH]
  unfold add_encoding_loop0_loop0
  step as ⟨cols, hCols⟩
  have hFour : cols.val = 4 := by omega
  split
  · rename_i hlt
    have hj : j.val < 4 := by scalar_tac
    step as ⟨base, hBase⟩
    step as ⟨idx, hIdx⟩
    step as ⟨word, hWord⟩
    step
    step as ⟨lo, hLo⟩
    step as ⟨row, hRow⟩
    step as ⟨prevLo, hpLo⟩
    step with encode_nibble_spec word as ⟨codeLo, hcLo⟩
    step as ⟨sumLo, hsLo⟩
    step
    step as ⟨row0, back0, hRow0, hBack0⟩
    step as ⟨updated0, hUpdated0⟩
    step
    step as ⟨hiIdx, hHiIdx⟩
    step as ⟨row1, hRow1⟩
    step as ⟨prevHi, hpHi⟩
    step as ⟨shifted, hShifted, _⟩
    step with encode_nibble_spec shifted as ⟨codeHi, hcHi⟩
    step as ⟨sumHi, hsHi⟩
    step
    step as ⟨hiIdx', hHiIdx'⟩
    step as ⟨row2, back1, hRow2, hBack1⟩
    step as ⟨updated1, hUpdated1⟩
    step as ⟨next, hNext⟩
    have heIdx : hiIdx' = hiIdx := UScalar.eq_of_val_eq (hHiIdx'.trans hHiIdx.symm)
    have hIdxVal : idx.val = 4*i.val+j.val := by rw [hIdx, hBase, hFour]; omega
    have hByte : word.val = (bvals message)[4*i.val+j.val]! := by
      rw [← hIdxVal, bvals_get _ _ (by scalar_tac), hWord]
    let written := back0 updated0
    have hWritten (a b : Nat) (ha : a < 8) (hb : b < 8) :
        coefficient written a b =
          if a = i.val ∧ b = lo.val then sumLo.val else coefficient product a b := by
      unfold written
      rw [hBack0, hUpdated0, hRow0, ← getElem!_pos _ i.val (by simpa using hi),
        coefficient_set _ _ _ _ _ ha hb]
    have hBoth (a b : Nat) (ha : a < 8) (hb : b < 8) :
        coefficient (back1 updated1) a b =
          if a = i.val ∧ b = hiIdx.val then sumHi.val
          else if a = i.val ∧ b = lo.val then sumLo.val else coefficient product a b := by
      rw [hBack1, hUpdated1, hRow2, heIdx, ← getElem!_pos _ i.val (by simpa using hi),
        coefficient_set _ _ _ _ _ ha hb, hWritten a b ha hb]
    have hPrevLo : prevLo.val = coefficient product i.val lo.val := by
      rw [coefficient, getElem!_pos product.val i.val (by simpa using hi), ← hRow,
        getElem!_pos _ _ (by scalar_tac), hpLo]
    have hPrevHi : prevHi.val = coefficient product i.val hiIdx.val := by
      have h : prevHi.val = coefficient written i.val hiIdx.val := by
        rw [coefficient, getElem!_pos written.val i.val (by simpa using hi), ← hRow1,
          getElem!_pos _ _ (by scalar_tac), hpHi]
      rw [h, hWritten _ _ hi (by scalar_tac), ite_eq_right (by omega)]
    have hRing : UScalar.size UScalarTy.U16 = FrodoSpec.q := by
      rw [UScalar.size_UScalarTyU16]
      simp [U16.size, U16.numBits, FrodoSpec.q]
    have hSumLo : sumLo.val = encodedSum message product i.val lo.val := by
      rw [hsLo, core.num.U16.wrapping_add_val_eq, hPrevLo, hcLo, hByte, encodedSum,
        hRing, show lo.val % 2 = 0 by omega, show lo.val/2 = j.val by omega]
      simp only [ite_true]
    have hSumHi : sumHi.val = encodedSum message product i.val hiIdx.val := by
      rw [hsHi, core.num.U16.wrapping_add_val_eq, hPrevHi, hcHi, hShifted,
        Nat.shiftRight_eq_div_pow, hByte, encodedSum, hRing,
        show hiIdx.val % 2 = 1 by omega, show hiIdx.val/2 = j.val by omega]
      simp only [Nat.one_ne_zero, ite_false, show 2^4 = 16 by decide]
    step with add_encoding_row message (back1 updated1) i next hi hlen as ⟨out, hOut⟩
    rename_i a ha b hb
    rw [hOut a ha b hb, hNext]
    by_cases hH : a = i.val ∧ b = hiIdx.val
    · obtain ⟨rfl, rfl⟩ := hH
      rw [ite_eq_right (by omega), hBoth _ _ ha hb, ite_eq_left (by omega),
        ite_eq_left (by omega), hSumHi]
    · by_cases hL : a = i.val ∧ b = lo.val
      · obtain ⟨rfl, rfl⟩ := hL
        rw [ite_eq_right (by omega), hBoth _ _ ha hb, ite_eq_right hH,
          ite_eq_left (by omega), ite_eq_left (by omega), hSumLo]
      · have he : (a = i.val ∧ j.val+1 ≤ b/2) ↔ (a = i.val ∧ j.val ≤ b/2) := by omega
        have hw : coefficient (back1 updated1) a b = coefficient product a b := by
          rw [hBoth a b ha hb, ite_eq_right hH, ite_eq_right hL]
        have hc : encodedSum message (back1 updated1) a b = encodedSum message product a b := by
          unfold encodedSum
          rw [hw]
        simp only [he, hw, hc]
  · simp only [WP.spec_ok]
    intro a ha b hb
    have hj : cols.val ≤ j.val := Nat.le_of_not_gt ‹¬j < cols›
    rw [ite_eq_right (by omega)]
termination_by 4 - j.val
decreasing_by scalar_decr_tac

private theorem add_encoding_rows (message : Slice U8) (product : Square) (i : Usize)
    (hlen : message.length = 32) :
    add_encoding_loop0 message product i ⦃ out =>
      ∀ a < 8, ∀ b < 8, coefficient out a b =
        if i.val ≤ a then encodedSum message product a b else coefficient product a b ⦄ := by
  have hWidth : WIDTH.val = 8 := by simp [WIDTH]
  unfold add_encoding_loop0
  split
  · have hi : i.val < 8 := by scalar_tac
    step with add_encoding_row message product i 0#usize hi hlen as ⟨written, hWritten⟩
    step as ⟨next, hNext⟩
    step with add_encoding_rows message written next hlen as ⟨out, hOut⟩
    rename_i a ha b hb
    rw [hOut a ha b hb, hNext, hWritten a ha b hb]
    unfold encodedSum
    rw [hWritten a ha b hb]
    simp only [Nat.zero_le, and_true]
    by_cases he : a = i.val
    · subst a
      simp
    · simp only [he, ite_false, show i.val+1 ≤ a ↔ i.val ≤ a by omega]
  · simp only [WP.spec_ok]
    intro a ha b hb
    rw [ite_eq_right (by scalar_tac)]
termination_by 8 - i.val
decreasing_by scalar_decr_tac

/-- Adding the complete 32-byte message agrees with the draft's nibble order
    and addition in the ring at every coefficient. -/
theorem add_encoding_spec (message : Slice U8) (product : Square) (hlen : message.length = 32) :
    add_encoding message product ⦃ out =>
      matrixOf out = FrodoSpec.matrix 8 8 fun i j =>
        (((matrixOf product)[i]!)[j]! + ((FrodoSpec.encode (bvals message))[i]!)[j]!) %
          FrodoSpec.q ⦄ := by
  unfold add_encoding
  step with add_encoding_rows message product 0#usize hlen as ⟨out, hOut⟩
  apply matrix_congr
  intro i hi j hj
  change i < 8 at hi
  change j < 8 at hj
  rw [hOut i hi j hj, ite_eq_left (Nat.zero_le i), matrixOf_get product hi hj, FrodoSpec.encode]
  simp only [FrodoSpec.width, matrix_get _ hi hj, encodedSum, List.getElem!_toArray,
    show (i*8+j)/2 = 4*i+j/2 by omega]

private def decodedByte (matrix : Square) (i : Nat) : Nat :=
  FrodoSpec.decodeNibble (coefficient matrix (i/4) (2*(i%4))) +
    16 * FrodoSpec.decodeNibble (coefficient matrix (i/4) (2*(i%4)+1))

private theorem combine_nibbles (lo hi : U8) (x : U8)
    (hl : lo.val < 16) (hh : hi.val < 16)
    (hx : x.val = (hi.val <<< 4) % U8.size) :
    (lo ||| x).val = lo.val + 16*hi.val := by
  rw [UScalar.val_or, hx, Nat.shiftLeft_eq]
  rw [show U8.size = 256 by simp [U8.size, U8.numBits, UScalarTy.numBits],
    Nat.mod_eq_of_lt (show hi.val * 2^4 < 256 by omega),
    Nat.or_comm, Nat.mul_comm hi.val, ← Nat.two_pow_add_eq_or_of_lt (i := 4) hl]
  omega

private theorem decode_row (matrix : Square) (message : Slice U8) (i j : Usize)
    (hi : i.val < 8) (hlen : message.length = 32) :
    decode_loop0_loop0 matrix message i j ⦃ out => out.length = 32 ∧
      ∀ k < 32, (bvals out)[k]! =
        if i.val = k/4 ∧ j.val ≤ k%4 then decodedByte matrix k
        else (bvals message)[k]! ⦄ := by
  have hWidth : WIDTH.val = 8 := by simp [WIDTH]
  unfold decode_loop0_loop0
  step as ⟨cols, hCols⟩
  have hFour : cols.val = 4 := by omega
  step
  split
  · rename_i hlt
    have hj : j.val < 4 := by scalar_tac
    step as ⟨lowIdx, hLowIdx⟩
    step as ⟨row, hRow⟩
    step as ⟨low, hLow⟩
    step with decode_nibble_spec low as ⟨lo, hLo⟩
    step
    step as ⟨highIdx, hHighIdx⟩
    step as ⟨high, hHigh⟩
    step with decode_nibble_spec high as ⟨hiNibble, hHi⟩
    step as ⟨shifted, hShifted, _⟩
    step as ⟨base, hBase⟩
    step as ⟨idx, hIdx⟩
    step as ⟨byte, hByte, _⟩
    step as ⟨updated, hUpdated⟩
    have hL : updated.length = 32 := by rw [hUpdated]; simpa
    step as ⟨next, hNext⟩
    step with decode_row matrix updated i next hi hL as ⟨out, hOutLen, hOut⟩
    refine ⟨hOutLen, ?_⟩
    intro k hk
    rw [hOut k hk, hNext, hUpdated]
    have hr : (bvals (message.set idx byte))[k]! =
        if k = idx.val then byte.val else (bvals message)[k]! := by
      have hM : k < (bvals message).length := by simp [bvals_length, hlen, hk]
      rw [bvals, Slice.set_val_eq, List.map_set, getElem!_pos _ k (by simpa [bvals] using hM)]
      by_cases eq : k = idx.val
      · subst k; simp
      · rw [List.getElem_set_ne (Ne.symm eq), ite_eq_right eq, getElem!_pos (bvals message) k hM]
        rfl
    rw [hr, hIdx, hBase, hFour]
    by_cases he : k = i.val*4+j.val
    · subst k
      have hr : (i.val*4+j.val)/4 = i.val := by omega
      have hc : (i.val*4+j.val)%4 = j.val := by omega
      simp only [hr, hc, Nat.not_succ_le_self, and_false, ite_false, le_refl, and_true, ite_true]
      have hlo : lo.val < 16 := by rw [hLo]; unfold FrodoSpec.decodeNibble; omega
      have hhi : hiNibble.val < 16 := by rw [hHi]; unfold FrodoSpec.decodeNibble; omega
      have hval := combine_nibbles lo hiNibble shifted hlo hhi hShifted
      rw [hByte, hval, hLo, hHi, decodedByte, hr, hc]
      have hRow' : matrix.val[i.val]! = row := by
        rw [getElem!_pos matrix.val _ (by simpa using hi), hRow]
      rw [coefficient, coefficient, hRow', ← hLowIdx, ← hHighIdx,
        getElem!_pos row.val lowIdx.val (by scalar_tac), getElem!_pos row.val highIdx.val (by scalar_tac),
        hLow, hHigh]
    · have hp : (i.val = k/4 ∧ j.val+1 ≤ k%4) ↔ (i.val = k/4 ∧ j.val ≤ k%4) := by omega
      simp only [hp, he, ite_false]
  · simp only [WP.spec_ok]
    refine ⟨hlen, ?_⟩
    intro k hk
    rw [ite_eq_right (by have : cols.val ≤ j.val := Nat.le_of_not_gt ‹¬j < cols›; omega)]
termination_by 4 - j.val
decreasing_by scalar_decr_tac

private theorem decode_rows (matrix : Square) (message : Slice U8) (i : Usize)
    (hlen : message.length = 32) :
    decode_loop0 matrix message i ⦃ out => out.length = 32 ∧
      ∀ k < 32, (bvals out)[k]! =
        if i.val ≤ k/4 then decodedByte matrix k else (bvals message)[k]! ⦄ := by
  have hWidth : WIDTH.val = 8 := by simp [WIDTH]
  unfold decode_loop0
  split
  · have hi : i.val < 8 := by scalar_tac
    step with decode_row matrix message i 0#usize hi hlen as ⟨written, hLen, hWritten⟩
    step as ⟨next, hNext⟩
    step with decode_rows matrix written next hLen as ⟨out, hOutLen, hOut⟩
    refine ⟨hOutLen, ?_⟩
    intro k hk
    rw [hOut k hk, hNext, hWritten k hk]
    simp only [Nat.zero_le, and_true]
    by_cases he : i.val = k/4
    · simp [he]
    · simp only [he, ite_false, show i.val+1 ≤ k/4 ↔ i.val ≤ k/4 by omega]
  · simp only [WP.spec_ok]
    refine ⟨hlen, ?_⟩
    intro k hk
    rw [ite_eq_right (by scalar_tac)]
termination_by 8 - i.val
decreasing_by scalar_decr_tac

/-- The successful decoder writes all 32 bytes of the rounded message. -/
theorem decode_spec (matrix : Square) (message : Slice U8) (hlen : message.length = 32) :
    decode matrix message ⦃ out =>
      bvals out = FrodoSpec.decode (FrodoSpec.matrix 8 8 (coefficient matrix)) ⦄ := by
  unfold FrodoSpec.decode
  unfold decode
  step with decode_rows matrix message 0#usize hlen as ⟨out, hOutLen, hOut⟩
  apply List.ext_getElem (by simp [bvals_length, hOutLen])
  intro k hk hk'
  have h32 : k < 32 := by simpa [bvals_length, hOutLen] using hk
  rw [← getElem!_pos (bvals out) k hk, hOut k h32, List.getElem_map, List.getElem_range]
  simp only [Nat.zero_le, ite_true, decodedByte]
  have get (a b : Nat) (ha : a < 8) (hb : b < 8) :
      ((FrodoSpec.matrix 8 8 (coefficient matrix))[a]!)[b]! = coefficient matrix a b := by
    unfold FrodoSpec.matrix
    rw [getElem!_pos _ a (by simpa using ha), _root_.Array.getElem_ofFn]
    rw [getElem!_pos _ b (by simpa using hb), _root_.Array.getElem_ofFn]
  rw [get (k/4) (2*(k%4)) (by omega) (by omega),
    get (k/4) (2*(k%4)+1) (by omega) (by omega)]

end qum.frodokem
