import QumProofs.MldsaNtt
import QumProofs.Fips204
import QumProofs.KeccakPrims

open Aeneas Aeneas.Std Result

namespace qum.mldsa.sampling

private def bitWord (b : Bool) : U32 := if b then 1#u32 else 0#u32

/-- The sign bit of the widened difference is exactly the unsigned borrow. -/
theorem at_least_eq (a b : U32) : at_least a b = ok (if b.val ≤ a.val then 1#u32 else 0#u32) := by
  unfold at_least
  simp only [lift, bind_ok, primitives.ct_barrier]
  let diff := core.num.U64.wrapping_sub (UScalar.cast .U64 a) (UScalar.cast .U64 b)
  let high : U64 := ⟨diff.bv >>> 63⟩
  have hshift : (diff >>> 63#i32) = ok high := rfl
  change Std.bind (diff >>> 63#i32) (fun r => ok (1#u32 ^^^ UScalar.cast .U32 r)) = _
  rw [hshift, bind_ok]
  have ha : a.val < 2^32 := a.hBounds
  have hb : b.val < 2^32 := b.hBounds
  have hsign : high.val = if b.val ≤ a.val then 0 else 1 := by
    change diff.val >>> 63 = _
    simp only [diff, core.num.U64.wrapping_sub_val_eq, U32.cast_U64_val_eq, Nat.shiftRight_eq_div_pow,
      UScalar.size_def, UScalarTy.numBits]
    split <;> omega
  by_cases h : b.val ≤ a.val
  · have hzero : high = 0#u64 := UScalar.eq_of_val_eq (by simpa [h] using hsign)
    rw [if_pos h, hzero]
    rfl
  · have hone : high = 1#u64 := UScalar.eq_of_val_eq (by simpa [h] using hsign)
    rw [if_neg h, hone]
    rfl

private theorem mask_false : core.num.U32.wrapping_sub 0#u32 (bitWord false) = 0#u32 := by decide
private theorem mask_true : core.num.U32.wrapping_sub 0#u32 (bitWord true) = 4294967295#u32 := by decide

private theorem select_false (old new : U32) : select old new (bitWord false) = ok old := by
  unfold select
  simp only [mask_false, lift, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [UScalar.val_xor, UScalar.val_and]

private theorem select_true (old new : U32) : select old new (bitWord true) = ok new := by
  unfold select
  simp only [mask_true, lift, bind_ok]
  congr 1
  apply U32.bv_eq_imp_eq
  simp [← BitVec.xor_assoc]

private theorem select_spec (old new : U32) (bit : Bool) :
    select old new (bitWord bit) ⦃ out => out = if bit then new else old ⦄ := by
  cases bit <;> simp [select_false, select_true]

private theorem cast_bit (b : Bool) : UScalar.cast_fromBool .U32 b = bitWord b := by
  cases b <;> rfl

private theorem cast_index (k : Usize) (hk : k.val < 256) : (UScalar.cast .U32 k).val = k.val := by
  simp [UScalar.cast_val_eq, UScalarTy.numBits]
  omega

private theorem insert_loop (c : arith.Coefficients) (i : Usize) (j sign previous : U32) (k : Usize)
    (hi : i.val < 256) :
    ball_insert_loop c i j sign previous k ⦃ out acc =>
      out.val = (if k.val ≤ j.val ∧ j.val < i.val then c.val.set j.val sign else c.val) ∧
      acc = (if k.val ≤ j.val ∧ j.val < i.val then previous ||| c.val[j.val]! else previous) ⦄ := by
  unfold ball_insert_loop
  split
  · rename_i hlt
    have hk : k.val < 256 := by scalar_tac
    step as ⟨kw, hkw⟩
    have hv : kw.val = k.val := by rw [hkw, cast_index k hk]
    have hEq : (kw = j) ↔ k.val = j.val := by scalar_tac
    simp only [cast_bit, hEq, primitives.ct_barrier]
    by_cases h : k.val = j.val
    · simp only [h, decide_true, lift, bind_ok]
      step as ⟨u, hu⟩
      have hu' : u = c.val[j.val]! := by
        rw [← h, getElem!_pos c.val k.val (by simpa using hk)]
        exact hu
      simp only [bind_ok, mask_true, select_true]
      have hm : (u &&& 4294967295#u32) = u := by
        apply U32.bv_eq_imp_eq
        simp
      simp only [hm]
      step as ⟨a, ha⟩
      step as ⟨k1, hk1⟩
      step with insert_loop a i j sign (previous ||| u) k1 hi as ⟨out, acc, hOut, hAcc⟩
      have hnext : ¬ k.val + 1 ≤ j.val := by omega
      have hlt' : j.val < i.val := by scalar_tac
      simp only [hk1, hnext, false_and, ↓reduceIte] at hOut hAcc
      refine ⟨?_, ?_⟩
      · rw [hOut, ha, Array.set_val_eq]
        simp [h, hlt']
      · rw [hAcc, hu']
        simp [h, hlt']
    · simp only [h, decide_false, lift, bind_ok]
      step as ⟨u, hu⟩
      simp only [bind_ok, mask_false, select_false]
      have hand : u &&& 0#u32 = 0#u32 := by
        apply U32.bv_eq_imp_eq
        simp
      have hor : previous ||| 0#u32 = previous := by
        apply U32.bv_eq_imp_eq
        simp
      simp only [hand, hor]
      step as ⟨a, ha⟩
      step as ⟨k1, hk1⟩
      step with insert_loop a i j sign previous k1 hi as ⟨out, acc, hOut, hAcc⟩
      have he : a.val = c.val := by
        rw [ha, Array.set_val_eq, hu, List.set_getElem_self]
      have hle : k.val + 1 ≤ j.val ↔ k.val ≤ j.val := by omega
      exact ⟨by simpa [he, hk1, hle] using hOut, by simpa [he, hk1, hle] using hAcc⟩
  · rename_i hge
    have hnone : ¬ (k.val ≤ j.val ∧ j.val < i.val) := by scalar_tac
    simp [hnone]
termination_by i.val - k.val
decreasing_by all_goals scalar_decr_tac

/-- The masked scan implements the two assignments in Algorithm 29, even
    when the selected index equals the pivot. -/
theorem ball_insert_spec (c : arith.Coefficients) (i : Usize) (j sign : U32)
    (hi : i.val < 256) (hj : j.val ≤ i.val) :
    ball_insert c i j sign ⦃ out =>
      out.val = (c.val.set i.val c.val[j.val]!).set j.val sign ⦄ := by
  unfold ball_insert
  step with insert_loop c i j sign 0#u32 0#usize hi as ⟨a, acc, ha, hacc⟩
  step as ⟨iw, hiw⟩
  have hv : iw.val = i.val := by rw [hiw, cast_index i hi]
  have hEq : (iw = j) ↔ i.val = j.val := by scalar_tac
  simp only [cast_bit, hEq, primitives.ct_barrier]
  by_cases h : i.val = j.val
  · simp only [h, decide_true, lift, select_true, bind_ok]
    step as ⟨out, ho⟩
    rw [ho, Array.set_val_eq]
    simp [ha, h, List.set_set]
  · simp only [h, decide_false, lift, select_false, bind_ok]
    step as ⟨out, ho⟩
    have hlt : j.val < i.val := by omega
    have hzero (w : U32) : 0#u32 ||| w = w := by
      apply U32.bv_eq_imp_eq
      simp
    rw [ho, Array.set_val_eq]
    simp [ha, hacc, hlt, hzero]
    exact List.set_comm _ _ (Ne.symm h)

private theorem and_bit_words (a b : Bool) : bitWord a &&& bitWord b = bitWord (a && b) := by
  cases a <;> cases b <;> decide

private theorem or_bit_words (a b : Bool) : bitWord a ||| bitWord b = bitWord (a || b) := by
  cases a <;> cases b <;> decide

private theorem not_bit_word (a : Bool) : 1#u32 ^^^ bitWord a = bitWord (!a) := by
  cases a <;> decide

/-- Read the first acceptable next byte, retaining its absolute position.
    After the sign bytes, every byte greater than the current pivot is skipped. -/
def firstBallByte (bytes : List Nat) (cursor pivot : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, pos =>
    if cursor ≤ pos ∧ bytes[pos]! ≤ pivot then some (bytes[pos]!, pos+1)
    else firstBallByte bytes cursor pivot fuel (pos+1)

private theorem scan_loop (bytes : Array U8 221#usize) (cursor pivot j next : U32)
    (already : Bool) (pos : Usize) :
    ball_index_loop bytes cursor pivot j next (bitWord already) pos ⦃ chosen after =>
      (chosen.val, after.val) = if already then (j.val, next.val) else
        (firstBallByte (abytes bytes) cursor.val pivot.val (221-pos.val) pos.val).getD (j.val, next.val) ⦄ := by
  unfold ball_index_loop
  split
  · rename_i hlt
    simp only [BALL_BYTES] at hlt
    have hp : pos.val < 221 := by scalar_tac
    step as ⟨b, hb⟩
    have hbval : (abytes bytes)[pos.val]! = b.val := by
      have hlen : pos.val < bytes.val.length := by simpa using hp
      rw [abytes, getElem!_pos (bytes.val.map (fun x : U8 => x.val)) pos.val (by simpa using hlen)]
      simp only [List.getElem_map, hb]
    have hpw : (UScalar.cast .U32 pos).val = pos.val := cast_index pos (by omega)
    have hb32 : (UScalar.cast .U32 b).val = b.val := by simp
    have hc : at_least (UScalar.cast .U32 pos) cursor = ok (bitWord (decide (cursor.val ≤ pos.val))) := by
      simp [at_least_eq, hpw, bitWord]
    have hbp : at_least pivot (UScalar.cast .U32 b) = ok (bitWord (decide (b.val ≤ pivot.val))) := by
      simp [at_least_eq, hb32, bitWord]
    let good := decide (cursor.val ≤ pos.val) && decide (b.val ≤ pivot.val)
    let take := good && !already
    simp only [lift, bind_ok, hc, hbp, and_bit_words, not_bit_word, or_bit_words, primitives.ct_barrier]
    change (do
      let j1 ← select j (UScalar.cast .U32 b) (bitWord take)
      let after ← UScalar.cast .U32 pos + 1#u32
      let next1 ← select next after (bitWord take)
      let pos1 ← pos + 1#usize
      ball_index_loop bytes cursor pivot j1 next1 (bitWord (already || take)) pos1) ⦃ chosen after =>
      (chosen.val, after.val) = if already then (j.val, next.val) else
        (firstBallByte (abytes bytes) cursor.val pivot.val (221-pos.val) pos.val).getD
          (j.val, next.val) ⦄
    step with select_spec j (UScalar.cast .U32 b) take as ⟨j1, hj1⟩
    step as ⟨after, ha⟩
    step with select_spec next after take as ⟨next1, hn⟩
    step as ⟨pos1, hpos1⟩
    step with scan_loop bytes cursor pivot j1 next1 (already || take) pos1 as ⟨chosen, after', ho⟩
    have hfuel : 221-pos.val = (221-(pos.val+1))+1 := by omega
    rw [ho, hpos1, hfuel, firstBallByte, hbval]
    cases already <;> by_cases hgood : cursor.val ≤ pos.val ∧ b.val ≤ pivot.val
    all_goals simp [take, good, hgood, ← Bool.decide_and, hj1, hn, ha, hpw, hb32]
  · rename_i hge
    simp only [BALL_BYTES] at hge
    have he : 221-pos.val = 0 := by scalar_tac
    simp [he, firstBallByte]
termination_by Usize.max - pos.val
decreasing_by scalar_decr_tac

private theorem firstBallByte_suffix (bytes : List Nat) (cursor pivot pos fuel : Nat)
    (h : bytes.length ≤ pos + fuel) (h' : pos + fuel ≤ bytes.length ∨ fuel = 0) :
    (firstBallByte bytes cursor pivot fuel pos).map
      (fun (b, after) => (b, bytes.drop after)) =
      Fips204.nextBallIndex pivot (bytes.drop (max cursor pos)) := by
  induction fuel generalizing pos with
  | zero =>
    have hge : bytes.length ≤ max cursor pos := by omega
    simp [firstBallByte, List.drop_eq_nil_of_le hge, Fips204.nextBallIndex]
  | succ fuel ih =>
    have hpos : pos < bytes.length := by omega
    have he : bytes.length = (pos+1) + fuel := by omega
    rw [firstBallByte, getElem!_pos bytes pos hpos]
    by_cases hc : cursor ≤ pos
    · rw [max_eq_right hc, List.drop_eq_getElem_cons hpos, Fips204.nextBallIndex]
      by_cases hb : bytes[pos] ≤ pivot
      · simp [hc, hb]
      · simp only [hc, hb, true_and, ↓reduceIte]
        simpa [max_eq_right (show cursor ≤ pos+1 by omega)] using
          ih (pos+1) (by omega) (by omega)
    · have hmax : max cursor pos = max cursor (pos+1) := by omega
      simpa only [hc, false_and, ↓reduceIte, hmax] using ih (pos+1) (by omega) (by omega)

private theorem firstBallByte_bounds (bytes : List Nat) (cursor pivot : Nat) (fuel pos j after : Nat)
    (hs : firstBallByte bytes cursor pivot fuel pos = some (j, after)) :
    cursor < after ∧ after ≤ pos + fuel ∧ j ≤ pivot := by
  induction fuel generalizing pos with
  | zero => simp [firstBallByte] at hs
  | succ f ih =>
    unfold firstBallByte at hs
    split at hs
    · rename_i h
      simp at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨by omega, by omega, by simpa [List.getElem!_eq_getElem?_getD] using h.2⟩
    · have := ih (pos+1) hs
      omega

/-- The fixed scan agrees with the standard's variable-length read operation
    and consumes the same prefix. The cursor 222 signals exhaustion. -/
theorem ball_index_spec (bytes : Array U8 221#usize) (cursor pivot : U32) :
    ball_index bytes cursor pivot ⦃ j next =>
      j.val ≤ pivot.val ∧
      (next.val = 222 ∨ cursor.val < next.val ∧ next.val ≤ 221) ∧
      (if next.val ≤ 221 then some (j.val, (abytes bytes).drop next.val) else none) =
        Fips204.nextBallIndex pivot.val ((abytes bytes).drop (max cursor.val 8)) ⦄ := by
  unfold ball_index
  simp only [BALL_BYTES, lift, bind_ok]
  step as ⟨next, hn⟩
  change ball_index_loop bytes cursor pivot pivot next (bitWord false) 8#usize ⦃ j after =>
    j.val ≤ pivot.val ∧ (after.val = 222 ∨ cursor.val < after.val ∧ after.val ≤ 221) ∧
      (if after.val ≤ 221 then some (j.val, (abytes bytes).drop after.val) else none) =
        Fips204.nextBallIndex pivot.val ((abytes bytes).drop (max cursor.val 8)) ⦄
  step with scan_loop bytes cursor pivot pivot next false 8#usize as ⟨j, after, ho⟩
  have hs := firstBallByte_suffix (abytes bytes) cursor.val pivot.val 8 213 (by simp [abytes])
    (by simp [abytes])
  simp only [Bool.false_eq_true, ↓reduceIte, hn] at ho
  cases he : firstBallByte (abytes bytes) cursor.val pivot.val 213 8 with
  | none =>
    simp [he] at hs ho
    rcases ho with ⟨hj, ha⟩
    simp [hj, ha, ← hs]
  | some pair =>
    rcases pair with ⟨index, pos⟩
    obtain ⟨hcur, hpos, hidx⟩ := firstBallByte_bounds _ _ _ _ _ _ _ he
    simp [he] at hs ho
    rcases ho with ⟨hj, ha⟩
    simp [hj, ha, hcur, hpos, hidx, ← hs]

end qum.mldsa.sampling
