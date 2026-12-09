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

private theorem reduce_index_spec (x : U64) (modulus : U32)
    (hm : 0 < modulus.val) (hx : x.val < 2 * modulus.val) :
    reduce_index x modulus ⦃ out => out.val < modulus.val ∧ out.val = x.val % modulus.val ⦄ := by
  have hm32 : modulus.val < 2^32 := modulus.lt_succ_max
  unfold reduce_index
  simp only [lift, bind_ok]
  let diff := core.num.U64.wrapping_sub x (UScalar.cast .U64 modulus)
  change (do let high ← diff >>> 63#i32
             let correction ← high * (UScalar.cast .U64 modulus)
             ok (UScalar.cast .U32 (core.num.U64.wrapping_add diff correction))) ⦃ out =>
    out.val < modulus.val ∧ out.val = x.val % modulus.val ⦄
  step as ⟨high, hhigh, _⟩
  have hd : diff.val = (x.val + (2^64 - modulus.val)) % 2^64 := by
    simp [diff, UScalar.size_def, UScalarTy.numBits]
  rw [Nat.shiftRight_eq_div_pow, hd] at hhigh
  change high.val = (x.val + (2^64 - modulus.val)) % 2^64 / 2^63 at hhigh
  have hbit : high.val = if x.val < modulus.val then 1 else 0 := by
    split <;> omega
  step as ⟨correction, hcorrection⟩
  · rw [hbit, U32.cast_U64_val_eq]
    split <;> scalar_tac
  have hc : correction.val = if x.val < modulus.val then modulus.val else 0 := by
    rw [hcorrection, hbit, U32.cast_U64_val_eq]
    split <;> simp
  have hout : (core.num.U64.wrapping_add diff correction).val = x.val % modulus.val := by
    rw [core.num.U64.wrapping_add_val_eq, hd, hc]
    simp only [UScalar.size_def, UScalarTy.U64_numBits_eq]
    by_cases h : x.val < modulus.val
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
      omega
    · rw [ite_eq_right h, Nat.mod_eq_sub_mod (by omega : modulus.val ≤ x.val),
        Nat.mod_eq_of_lt (by omega : x.val - modulus.val < modulus.val)]
      omega
  have hmod := Nat.mod_lt x.val hm
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hout,
    Nat.mod_eq_of_lt (lt_trans hmod hm32)]
  exact ⟨hmod, trivial⟩

private theorem reciprocal_bound (x d : Nat) (hx : x < 2^32) (hd : 0 < d) :
    let m := (2^32 - 1) / d
    let q := x * m / 2^32
    q * d ≤ x ∧ x < q * d + 2*d := by
  let b : Nat := 2^32
  let m := (b - 1) / d
  let q := x * m / b
  change q * d ≤ x ∧ x < q * d + 2*d
  have hb : 0 < b := by decide
  have hml : m * d ≤ b := le_trans (Nat.div_mul_le_self (b-1) d) (Nat.sub_le ..)
  have hmh : b ≤ m * d + d := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
    change b-1 < (m+1)*d at h
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have hql : q * b ≤ x * m := Nat.div_mul_le_self _ _
  have hqh : x * m < (q + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self q)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hb
    calc
      q*d*b = q*b*d := by rw [Nat.mul_right_comm]
      _ ≤ x*m*d := Nat.mul_le_mul_right d hql
      _ = x*(m*d) := Nat.mul_assoc _ _ _
      _ ≤ x*b := Nat.mul_le_mul_left x hml
  · apply (Nat.mul_lt_mul_right hb).mp
    calc
      x*b ≤ x*(m*d+d) := Nat.mul_le_mul_left x hmh
      _ = (x*m)*d + x*d := by rw [Nat.mul_add, Nat.mul_assoc]
      _ < ((q+1)*b)*d + b*d := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hqh hd)
        (Nat.mul_lt_mul_of_pos_right hx hd)
      _ = (q*d + 2*d)*b := by ring

@[step] theorem reference_lane_spec (rand : U64) (pass slice lane lanes reciprocal : U32)
    (hl : lane.val < lanes.val) (hr : reciprocal.val = U32.max / lanes.val) :
    reference_lane rand pass slice lane lanes reciprocal ⦃ out => out.val < lanes.val ∧
      out.val = RFC9106.referenceLane (rand.val / 2^32) pass.val slice.val lane.val lanes.val ⦄ := by
  have hunpack : rand.val / 2^32 < 2^32 := by scalar_tac
  have hlanes : 0 < lanes.val := by omega
  have fit := fitProduct (rand.val / 2^32) reciprocal.val hunpack (by scalar_tac)
  have hquotient := reciprocal_bound (rand.val / 2^32) lanes.val hunpack hlanes
  have hr' : reciprocal.val = (2^32-1) / lanes.val := by simpa [U32.max, U32.numBits] using hr
  dsimp only at hquotient
  rw [← hr'] at hquotient
  have reduce : (do
      let j2 ← rand >>> 32#i32
      let product ← j2 * (UScalar.cast .U64 reciprocal)
      let quotient ← product >>> 32#i32
      let consumed ← quotient * (UScalar.cast .U64 lanes)
      let remainder ← j2 - consumed
      reduce_index remainder lanes) ⦃ out =>
        out.val < lanes.val ∧ out.val = (rand.val / 2^32) % lanes.val ⦄ := by
    step as ⟨j2, hj, _⟩
    have hj' : j2.val = rand.val / 2^32 := by simpa [Nat.shiftRight_eq_div_pow] using hj
    step as ⟨product, hp⟩
    step as ⟨q, hq, _⟩
    have hq' : q.val = (rand.val / 2^32) * reciprocal.val / 2^32 := by
      simpa [Nat.shiftRight_eq_div_pow, hp, hj'] using hq
    rw [← hq', ← hj'] at hquotient
    have hfit : q.val * lanes.val ≤ U64.max := by
      rw [U64.max_eq]
      exact le_trans hquotient.1 j2.le_max
    step as ⟨consumed, hc⟩
    have hc' : consumed.val = q.val * lanes.val := by simpa using hc
    step as ⟨rest, hrest⟩
    have hx : rest.val < 2*lanes.val := by rw [hrest, hc']; omega
    step with reduce_index_spec rest lanes hlanes hx as ⟨out, hout, heq⟩
    have he : j2.val = rest.val + q.val * lanes.val := by rw [hrest, hc']; omega
    refine ⟨hout, ?_⟩
    rw [heq, ← hj', he, Nat.add_mul_mod_self_right]
  unfold reference_lane
  simp only [lift, bind_ok]
  split <;> rename_i hp
  · split <;> rename_i hs
    · simp_all [RFC9106.referenceLane, UScalar.eq_equiv]
    · have hsv : slice.val ≠ 0 := by scalar_tac
      simpa [RFC9106.referenceLane, hsv] using reduce
  · have hpv : pass.val ≠ 0 := by scalar_tac
    simpa [RFC9106.referenceLane, hpv] using reduce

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
  have haFit : area.val < 4*s.val := by
    rw [harea]
    change (if same then completed + i.val - 1 else completed - (if i.val = 0 then 1 else 0)) < _
    split <;> omega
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
  step with reduce_index_spec total len (by rw [hlen]; omega)
    (by rw [ht, hlen]; simp; omega) as ⟨off, hmod, hoff⟩
  rw [hlen] at hmod
  refine ⟨hmod, ?_⟩
  simp [RFC9106.referenceColumn, hoff, hlen, ht, hstart, hrel, hm, hy, hh', harea]

end qum.kdf.algorithm
