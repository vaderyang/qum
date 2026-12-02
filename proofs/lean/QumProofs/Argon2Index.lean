import Qum.Funs
import QumProofs.Rfc9106

open Aeneas Aeneas.Std Result

namespace qum.kdf.algorithm

@[step] theorem segment_length_spec (m p : U32) :
    segment_length m p ⦃ out => out.map (fun s => s.val) =
      (if 0 < p.val ∧ p.val < 2^24 ∧ 8*p.val ≤ m.val
       then some (m.val/(4*p.val)) else none) ⦄ := by
  unfold segment_length
  split
  · simp only [WP.spec_ok, Option.map_none, ite_eq_right (show ¬ (0 < p.val ∧ p.val < 2^24 ∧ 8*p.val ≤ m.val) by scalar_tac)]
  · step as ⟨bound, hb, _⟩
    have hb' : bound.val = 2^24 := by simpa [U32.size, U32.numBits] using hb
    split
    · simp only [WP.spec_ok, Option.map_none, ite_eq_right (show ¬ (0 < p.val ∧ p.val < 2^24 ∧ 8*p.val ≤ m.val) by scalar_tac)]
    · step
      split
      · simp only [WP.spec_ok, Option.map_none, ite_eq_right (show ¬ (0 < p.val ∧ p.val < 2^24 ∧ 8*p.val ≤ m.val) by scalar_tac)]
      · step*
        have valid : 0 < p.val ∧ p.val < 2^24 ∧ 8*p.val ≤ m.val := by scalar_tac
        simp only [ite_eq_left valid, Option.map_some, i3_post, i2_post]

private theorem fitProduct (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    a*b < 2^64 := by
  calc
    a*b ≤ (2^32-1)*(2^32-1) := Nat.mul_le_mul (by omega) (by omega)
    _ < 2^64 := by decide

@[step] theorem reference_lane_spec (rand : U64) (pass slice lane lanes : U32)
    (hl : lane.val < lanes.val) :
    reference_lane rand pass slice lane lanes ⦃ out => out.val < lanes.val ∧
      out.val = RFC9106.referenceLane (rand.val / 2^32) pass.val slice.val lane.val lanes.val ⦄ := by
  have hunpack : rand.val / 2^32 < 2^32 := by scalar_tac
  unfold reference_lane
  split
  · split
    · simp_all [RFC9106.referenceLane, UScalar.eq_equiv]
    · step as ⟨high, hhigh, _⟩
      have he : (UScalar.cast .U32 high).val = rand.val/2^32 := by
        rw [UScalar.cast_val_eq, hhigh, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt hunpack
      simp only [lift, bind_ok]
      step
      simp_all [RFC9106.referenceLane, UScalar.eq_equiv, Nat.mod_lt _ (by omega : 0 < lanes.val)]
  · step as ⟨high, hhigh, _⟩
    have he : (UScalar.cast .U32 high).val = rand.val/2^32 := by
      rw [UScalar.cast_val_eq, hhigh, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt hunpack
    simp only [lift, bind_ok]
    step
    simp_all [RFC9106.referenceLane, UScalar.eq_equiv, Nat.mod_lt _ (by omega : 0 < lanes.val)]

@[step] theorem reference_column_spec (j1 pass slice : U32) (same : Bool) (i s : U32)
    (hs : 2 ≤ s.val) (hfit : 4*s.val ≤ U32.max) (hsl : slice.val < 4) (hi : i.val < s.val)
    (hfirst : pass.val = 0 → slice.val = 0 → same = true ∧ 2 ≤ i.val) :
    reference_column j1 pass slice same i s ⦃ out => out.val < 4*s.val ∧
      out.val = RFC9106.referenceColumn j1.val pass.val slice.val i.val s.val same ⦄ := by
  let completed := (if pass.val = 0 then slice.val else 3) * s.val
  have hc : completed ≤ 3*s.val := by
    unfold completed
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    · rfl
  have hc0 : (pass.val ≠ 0 ∨ slice.val ≠ 0) → s.val ≤ completed := by
    intro hp
    unfold completed
    split <;> rename_i hp'
    · exact (Nat.le_mul_of_pos_left _ (by omega))
    · omega
  have base_spec : (if pass = 0#u32 then slice * s else 3#u32 * s) ⦃ b =>
      b.val = completed ⦄ := by
    split <;> rename_i hp
    · have hle := Nat.mul_le_mul_right s.val (show slice.val ≤ 3 by omega)
      step as ⟨b, hb⟩
      have hpv : pass.val = 0 := by scalar_tac
      simpa [completed, hpv] using hb
    · step as ⟨b, hb⟩
      have hpv : pass.val ≠ 0 := by scalar_tac
      simpa [completed, hpv] using hb

  unfold reference_column
  step with base_spec as ⟨base, hbase⟩
  have area_spec : (if same then (do let a ← base + i; a - 1#u32)
      else if i = 0#u32 then base - 1#u32 else ok base) ⦃ a =>
        a.val = RFC9106.windowSize pass.val slice.val i.val s.val same ∧ 0 < a.val ⦄ := by
    have windowBound : (pass.val ≠ 0 ∨ slice.val ≠ 0) →
        s.val ≤ base.val := by
      change base.val = completed at hbase
      rw [hbase]
      exact hc0
    by_cases first : pass.val = 0 ∧ slice.val = 0
    · have ⟨htrue, hidx⟩ := hfirst first.1 first.2
      simp only [htrue, ite_true]
      step as ⟨tmp, ht⟩
      step as ⟨a, ha⟩
      exact ⟨by simp [RFC9106.windowSize, ha, ht, hbase],
        by omega⟩
    · have hbase2 : 2 ≤ base.val := le_trans hs (windowBound (by omega))
      cases same
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · step as ⟨a, ha⟩
          exact ⟨by simp_all [RFC9106.windowSize, completed, UScalar.eq_equiv], by omega⟩
        · simp_all [WP.spec_ok, RFC9106.windowSize, completed, UScalar.eq_equiv]
          omega
      · simp only [ite_true]
        step as ⟨tmp, ht⟩
        step as ⟨a, ha⟩
        exact ⟨by simp_all [RFC9106.windowSize, completed, UScalar.eq_equiv], by omega⟩

  step with area_spec as ⟨area, harea, hpositive⟩
  have sq_fit := fitProduct j1.val j1.val (by scalar_tac) (by scalar_tac)
  have x_fit : j1.val*j1.val / 2^32 < 2^32 := by omega
  have prod_fit := fitProduct area.val (j1.val*j1.val/2^32) (by scalar_tac) x_fit
  have y_fit : area.val * (j1.val*j1.val/2^32) / 2^32 < area.val := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).2
    exact Nat.mul_lt_mul_of_pos_left x_fit hpositive
  simp only [lift, bind_ok]
  step as ⟨sq, hsq⟩
  step as ⟨x, hx, _⟩
  have hx' : x.val = j1.val*j1.val/2^32 := by simpa [Nat.shiftRight_eq_div_pow, hsq] using hx
  step as ⟨prod, hp⟩
  step as ⟨high, hh, _⟩
  have hh' : high.val = area.val * (j1.val*j1.val/2^32) / 2^32 := by
    simpa [Nat.shiftRight_eq_div_pow, hp, hx'] using hh
  have high_fit : high.val < 2^32 := by rw [hh']; scalar_tac
  have hy : (UScalar.cast .U32 high).val = high.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt high_fit
  step as ⟨minus, hm⟩
  step as ⟨relative, hrel⟩
  have start_spec : (if pass = 0#u32 then ok 0#u32
      else if slice = 3#u32 then ok 0#u32 else (do let a ← slice+1#u32; a*s)) ⦃ start =>
        start.val = RFC9106.windowStart pass.val slice.val s.val ∧ start.val < 4*s.val ⦄ := by
    split <;> rename_i hr
    · have hzero : pass.val = 0 := by scalar_tac
      simp [RFC9106.windowStart, hzero]; omega
    · have hnonzero : pass.val ≠ 0 := by scalar_tac
      split <;> rename_i hz
      · have hlast : slice.val = 3 := by scalar_tac
        simp [RFC9106.windowStart, hlast]; omega
      · have hs' : slice.val+1 < 4 := by scalar_tac
        have hlt := Nat.mul_lt_mul_of_pos_right hs' (by omega : 0 < s.val)
        step as ⟨a, ha⟩
        step as ⟨start, hstart⟩
        refine ⟨?_, by rw [hstart, ha]; exact hlt⟩
        rw [hstart, ha, RFC9106.windowStart, ite_eq_right hnonzero, Nat.mod_eq_of_lt hs']
  step with start_spec as ⟨start, hstart, hstartlt⟩
  step as ⟨total, ht⟩
  step as ⟨len, hlen⟩
  step as ⟨off, hoff⟩
  have hmod : off.val < 4*s.val := by
    rw [hoff]
    simp [hlen, Nat.mod_lt _ (by omega : 0 < 4*s.val)]
  have hoff' : (UScalar.cast .U32 off).val = off.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    scalar_tac
  simp only [hoff', hmod, true_and]
  simp [RFC9106.referenceColumn, hoff, hlen, ht, hstart, hrel, hm, hy, hh', harea]

end qum.kdf.algorithm
