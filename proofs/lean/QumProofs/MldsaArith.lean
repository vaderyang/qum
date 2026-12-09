import Qum.Funs
import QumProofs.Fips204Math

open Aeneas Aeneas.Std Result

namespace qum.mldsa.arith

private def foldResidue (x : Nat) : Nat := x % 8388608 + x / 8388608 * 8191

private theorem fold_residue (x : Nat) : foldResidue x % Fips204.q = x % Fips204.q := by
  have he : x = foldResidue x + Fips204.q * (x / 8388608) := by
    simp only [foldResidue, Fips204.q]
    omega
  conv_rhs => rw [he]
  rw [Nat.add_mod]
  simp

@[step] theorem reduce_once_spec (x : U32) (hx : x.val < 2 * Fips204.q) :
    reduce_once x ⦃ r => r.val = x.val % Fips204.q ∧ r.val < Fips204.q ⦄ := by
  unfold reduce_once
  simp only [primitives.ct_barrier, lift, bind_ok]
  let reduced := core.num.U32.wrapping_sub x Q
  change (do
    let sign ← reduced >>> 31#i32
    let mask := core.num.U32.wrapping_sub 0#u32 sign
    ok (core.num.U32.wrapping_add reduced (mask &&& Q))) ⦃ r =>
      r.val = x.val % Fips204.q ∧ r.val < Fips204.q ⦄
  step as ⟨sign, hsign⟩
  have hr : reduced.val = (x.val + 4286586879) % 4294967296 := by
    simp [reduced, Q, UScalar.size_def, UScalarTy.numBits]
  rw [Nat.shiftRight_eq_div_pow, hr] at hsign
  change sign.val = (x.val + 4286586879) % 4294967296 / 2147483648 at hsign
  have hx' : x.val < 16760834 := hx
  by_cases h : x.val < 8380417
  · have hbit : sign = 1#u32 := UScalar.eq_of_val_eq (by simp; omega)
    have hmask : core.num.U32.wrapping_sub 0#u32 1#u32 &&& Q = Q := by unfold Q; decide
    rw [hbit, hmask]
    simp [hr, Q, Fips204.q, U32.size, U32.numBits, UScalarTy.numBits]
    omega
  · have hbit : sign = 0#u32 := UScalar.eq_of_val_eq (by simp; omega)
    have hmask : core.num.U32.wrapping_sub 0#u32 0#u32 &&& Q = 0#u32 := by unfold Q; decide
    rw [hbit, hmask]
    simp [hr, Q, Fips204.q, U32.size, U32.numBits, UScalarTy.numBits]
    omega

@[step] theorem add_q_spec (x y : U32) (hx : x.val < Fips204.q) (hy : y.val < Fips204.q) :
    add_q x y ⦃ r => r.val = Fips204.add x.val y.val ∧ r.val < Fips204.q ⦄ := by
  unfold add_q
  step
  · simp [Fips204.q, U32.max, U32.numBits, UScalarTy.numBits] at *
    omega
  step with reduce_once_spec i (by omega) as ⟨r, hr, hb⟩
  exact ⟨by simpa only [Fips204.add, i_post] using hr, hb⟩

@[step] theorem sub_q_spec (x y : U32) (hx : x.val < Fips204.q) (hy : y.val < Fips204.q) :
    sub_q x y ⦃ r => r.val = Fips204.sub x.val y.val ∧ r.val < Fips204.q ⦄ := by
  unfold sub_q
  have hq : Q.val = Fips204.q := by simp [Q, Fips204.q]
  step
  · simp [Q, Fips204.q, U32.max, U32.numBits, UScalarTy.numBits] at *
    omega
  step
  step with reduce_once_spec i1 (by rw [i1_post, i_post, hq]; omega)
    as ⟨r, hr, hb⟩
  exact ⟨by simpa only [i1_post, i_post, hq, Fips204.sub_eq_add_then_sub] using hr, hb⟩

private theorem fold_q_spec (x : U64) :
    fold_q x ⦃ r => r.val = foldResidue x.val ⦄ := by
  have hmask (n : Nat) : n &&& 8388607 = n % 8388608 := Nat.and_two_pow_sub_one_eq_mod n 23
  unfold fold_q
  step*
  simp_all [foldResidue, UScalar.val_and, Nat.shiftRight_eq_div_pow]

@[step] theorem reduce_product_spec (x : U64) (hx : x.val < 2^46) :
    reduce_product x ⦃ r => r.val = x.val % Fips204.q ∧ r.val < Fips204.q ⦄ := by
  unfold reduce_product
  step with fold_q_spec x
  step with fold_q_spec i
  step with fold_q_spec i1
  have hsmall : r.val < 2 * Fips204.q := by
    have hfirst : i.val < 2^36 := by
      simp only [i_post, foldResidue]
      omega
    have hsecond : i1.val < 9 * 2^23 := by
      simp only [i1_post, foldResidue]
      omega
    simp only [r_post, foldResidue, Fips204.q]
    omega
  step
  have hcast : i2.val = r.val := by
    simp [i2_post, UScalar.cast_val_eq, UScalarTy.numBits]
    simp [Fips204.q] at hsmall
    omega
  step with reduce_once_spec i2 (hcast ▸ hsmall) as ⟨out, ho, hb⟩
  refine ⟨?_, hb⟩
  simpa only [hcast, r_post, i1_post, i_post, fold_residue] using ho

@[step] theorem mul_q_spec (x y : U32) (hx : x.val < Fips204.q) (hy : y.val < Fips204.q) :
    mul_q x y ⦃ r => r.val = Fips204.mul x.val y.val ∧ r.val < Fips204.q ⦄ := by
  unfold mul_q
  step
  step
  have hi : i.val = x.val := by simp [i_post]
  have hi1 : i1.val = y.val := by simp [i1_post]
  have hmul : x.val * y.val < 2^46 := by
    calc
      x.val * y.val ≤ Fips204.q * Fips204.q := Nat.mul_le_mul (by omega) (by omega)
      _ < 2^46 := by decide
  step
  step with reduce_product_spec i2 (by simpa [i2_post, hi, hi1] using hmul)
    as ⟨r, hr, hb⟩
  exact ⟨by simpa only [Fips204.mul, i2_post, hi, hi1] using hr, hb⟩

@[step] theorem from_signed_spec (x : I32)
    (hx : -(Fips204.q : Int) < x.val) (hy : x.val < Fips204.q) :
    from_signed x ⦃ r => r.val = Fips204.modQ x.val ∧ r.val < Fips204.q ⦄ := by
  unfold from_signed
  step*
  all_goals
    subst_vars
    simp [Q, UScalar.hcast_val_eq, IScalar.hcast_val_eq, UScalarTy.numBits,
      I32.max, I32.min, I32.numBits, IScalarTy.numBits, Fips204.q, Fips204.modQ] at *
    omega

private theorem cast_i32 (x : U32) (hx : x.val < 2^31) :
    (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits]
  omega

@[step] theorem centered_spec (x : U32) (hx : x.val < Fips204.q) :
    centered x ⦃ r => r.val = Fips204.centeredMod Fips204.q x.val ⦄ := by
  unfold centered
  have hcast := cast_i32 x (by simp [Fips204.q] at hx; omega)
  rw [Fips204.centeredMod, Nat.mod_eq_of_lt hx]
  step as ⟨v, hv⟩
  have hval : v.val = x.val := by rw [hv, hcast]
  step as ⟨mid, hmid⟩
  have hm : mid.val = 4190208 := by simpa [Q] using hmid
  have hcmp : decide (mid < x) = decide (4190208 < x.val) := by
    change decide (mid.val < x.val) = _
    rw [hm]
  rw [hcmp]
  by_cases h : 4190208 < x.val
  all_goals
    simp only [h, decide_true, decide_false]
    step*
    all_goals
      subst_vars
      simp_all [Q, UScalar.hcast_val_eq, I32.max, I32.min,
        I32.numBits, IScalarTy.numBits, Fips204.q]
    omega

private theorem centeredAbs (x : Nat) (hx : x < Fips204.q) :
    (Fips204.centeredMod Fips204.q x).natAbs = min x (Fips204.q - x) := by
  rw [Fips204.centeredMod, Nat.mod_eq_of_lt hx]
  simp only [Fips204.q]
  by_cases h : 8380417 / 2 < x
  · have hneg : (x : Int) - 8380417 ≤ 0 := by simp [Fips204.q] at hx; omega
    have habs := Int.ofNat_natAbs_of_nonpos hneg
    simp only [gt_iff_lt, h, ↓reduceIte]
    omega
  · simp only [gt_iff_lt, h, ↓reduceIte, Int.natAbs_natCast]
    omega

@[step] theorem outside_bound_spec (x bound : U32) (hx : x.val < Fips204.q)
    (hb : bound.val ≤ Fips204.q) :
    outside_bound x bound ⦃ r =>
      r.val = if (Fips204.centeredMod Fips204.q x.val).natAbs < bound.val then 0 else 1 ⦄ := by
  unfold outside_bound
  rw [centeredAbs x.val hx]
  step as ⟨hi, hhi, _⟩
  · simpa [Q, Fips204.q] using hb
  have hhi' : hi.val = Fips204.q - bound.val := by simpa [Q, Fips204.q] using hhi
  simp only [UScalar.cast_fromBool_val_eq, UScalar.le_equiv, hhi']
  by_cases h₁ : bound.val ≤ x.val <;> by_cases h₂ : x.val ≤ Fips204.q - bound.val
  all_goals
    simp [h₁, h₂]
    all_goals omega

theorem round8192 (x : Nat) :
    Fips204.power2Round x =
      ((x + 4095) / 8192, (x : Int) - ((x + 4095) / 8192 : Nat) * 8192) := by
  simp only [Fips204.power2Round, Fips204.centeredMod]
  norm_num only
  split <;> congr 1 <;> omega

@[step] theorem power2round_spec (x : U32) (hx : x.val < Fips204.q) :
    power2round x ⦃ hi lo =>
      hi.val = (Fips204.power2Round x.val).1 ∧
      lo.val = Fips204.modQ (Fips204.power2Round x.val).2 ∧ lo.val < Fips204.q ⦄ := by
  unfold power2round
  rw [round8192]
  have hcast := cast_i32 x (by simp [Fips204.q] at hx; omega)
  have hx' : x.val < 8380417 := hx
  step as ⟨plus, hp⟩
  step as ⟨high, hh⟩
  rw [Nat.shiftRight_eq_div_pow] at hh
  change high.val = plus.val / 8192 at hh
  step as ⟨sx, hsx⟩
  have hsx' : sx.val = x.val := hsx ▸ hcast
  step as ⟨multiple, hm⟩
  have hmv : multiple.val < 2^31 := by rw [hm, hh, hp]; omega
  step as ⟨sm, hsm⟩
  have hsm' : sm.val = multiple.val := hsm ▸ cast_i32 multiple hmv
  step as ⟨slo, hsl⟩
  step with from_signed_spec slo
    (by rw [hsl, hsm', hsx', hm, hh, hp]; simp [Fips204.q]; omega)
    (by rw [hsl, hsm', hsx', hm, hh, hp]; simp [Fips204.q]; omega)
    as ⟨lo, hl, hlo⟩
  refine ⟨by omega, ?_, hlo⟩
  rw [hl]
  congr 1
  simp only [hsl, hsm', hsx', hm, hh, hp, Nat.cast_mul, Nat.cast_ofNat]

private def roundedDecomposition (g x : Nat) : Nat × Int :=
  let high := (x + g - 1) / (2 * g)
  let rounded := high * (2 * g)
  if rounded = Fips204.q - 1 then
    (0, (x : Int) - (rounded : Int) - 1)
  else (high, (x : Int) - (rounded : Int))

private theorem decompose_formula (g x : Nat) (hg : g = 95232 ∨ g = 261888) :
    Fips204.decompose g x = roundedDecomposition g x := by
  have hl : Fips204.centeredMod (2*g) x =
      (x : Int) - (((x + g - 1) / (2*g)) * (2*g) : Nat) := by
    rcases hg with rfl | rfl <;> unfold Fips204.centeredMod <;>
      norm_num only <;> split <;> omega
  have hpos : 0 < 2*g := by rcases hg with rfl | rfl <;> decide
  unfold Fips204.decompose roundedDecomposition
  rw [hl]
  simp only [sub_sub_cancel, Int.toNat_natCast, Nat.mul_div_cancel _ hpos]

@[step] theorem decompose_spec (x gamma2 : U32) (hx : x.val < Fips204.q)
    (hg : gamma2 = 95232#u32 ∨ gamma2 = 261888#u32) :
    decompose x gamma2 ⦃ high low =>
      high.val = (Fips204.decompose gamma2.val x.val).1 ∧
      low.val = (Fips204.decompose gamma2.val x.val).2 ⦄ := by
  have hx' : x.val < 8380417 := hx
  rw [decompose_formula _ _ (by rcases hg with rfl | rfl <;> simp)]
  have hxcast := cast_i32 x (by omega)
  unfold decompose
  rcases hg with rfl | rfl
  all_goals
    simp only [Q, show (261888#u32 = 95232#u32) = False by decide, ↓reduceIte]
    step as ⟨alpha, ha⟩
    step as ⟨plus, hp⟩
    step as ⟨shifted, hs, _⟩
    step as ⟨n, hn, _⟩
    step as ⟨product, hproduct⟩
    step as ⟨high, hhigh, _⟩
    have hh : high.val = shifted.val / alpha.val := by
      simp [Nat.shiftRight_eq_div_pow, hhigh, hproduct, hn, ha]
      omega
    clear hn hproduct hhigh
    step as ⟨multiple, hm⟩
    step as ⟨q1, hq1, _⟩
    have hsmall : multiple.val < 2^31 := by
      simp only [hm, ha, hh, hs, hp] at *
      simp at *
      omega
    have hcast := cast_i32 multiple hsmall
    have hq1' : q1.val = 8380416 := by simpa using hq1
    have ht : multiple = q1 ↔ multiple.val = 8380416 := by
      constructor
      · intro h
        simpa [h] using hq1'
      · intro h
        scalar_tac
    simp only [ht]
    by_cases hwrap : multiple.val = 8380416
    all_goals
      simp only [hwrap, decide_true, decide_false]
      step*
      all_goals
        subst_vars
        simp_all [roundedDecomposition, Fips204.q,
          I32.max, I32.numBits, IScalarTy.numBits, UScalar.hcast_val_eq]
      omega

theorem decompose_bounds (x g : Nat) (hx : x < Fips204.q)
    (hg : g = 95232 ∨ g = 261888) :
    (Fips204.decompose g x).1 < (Fips204.q - 1) / (2*g) ∧
    -(g : Int) ≤ (Fips204.decompose g x).2 ∧ (Fips204.decompose g x).2 ≤ g := by
  rw [decompose_formula g x hg]
  rcases hg with rfl | rfl <;> norm_num [roundedDecomposition, Fips204.q] at *
  all_goals split_ifs with hwrap <;> (try simp [hwrap]) <;> omega

@[step] theorem high_bits_spec (x g : U32) (hx : x.val < Fips204.q)
    (hg : g = 95232#u32 ∨ g = 261888#u32) :
    high_bits x g ⦃ h => h.val = Fips204.highBits g.val x.val ⦄ := by
  unfold high_bits
  step with decompose_spec x g hx hg as ⟨high, _, hh, _⟩
  exact hh

@[step] theorem low_bits_spec (x g : U32) (hx : x.val < Fips204.q)
    (hg : g = 95232#u32 ∨ g = 261888#u32) :
    low_bits x g ⦃ l => l.val = Fips204.modQ (Fips204.lowBits g.val x.val) ∧ l.val < Fips204.q ⦄ := by
  unfold low_bits
  step with decompose_spec x g hx hg as ⟨_, low, _, hl⟩
  have hg' : g.val = 95232 ∨ g.val = 261888 := by rcases hg with rfl | rfl <;> simp
  obtain ⟨_, h₁, h₂⟩ := decompose_bounds x.val g.val hx hg'
  have hgq : g.val < Fips204.q := by rcases hg' with h | h <;> rw [h] <;> decide
  step with from_signed_spec low (by omega) (by omega) as ⟨r, hr, hw⟩
  exact ⟨by simpa only [hl, Fips204.lowBits] using hr, hw⟩

@[step] theorem make_hint_spec (delta x g : U32) (hx : x.val < Fips204.q)
    (hd : delta.val < Fips204.q) (hg : g = 95232#u32 ∨ g = 261888#u32) :
    make_hint delta x g ⦃ hint => hint.val = Fips204.makeHint g.val delta.val x.val ⦄ := by
  unfold make_hint
  step with high_bits_spec x g hx hg as ⟨high, hh⟩
  step with add_q_spec x delta hx hd as ⟨y, hy, hw⟩
  step with high_bits_spec y g hw hg as ⟨high', hh'⟩
  have he : (high = high') ↔ high.val = high'.val := by scalar_tac
  unfold Fips204.makeHint
  rw [← hy, ← hh, ← hh']
  simp only [← he]
  by_cases h : high = high' <;> simp [h]

private theorem decide_toNat (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by
  split <;> simp_all

@[step] theorem use_hint_spec (hint : U8) (x g : U32) (hx : x.val < Fips204.q)
    (hg : g = 95232#u32 ∨ g = 261888#u32) :
    use_hint hint x g ⦃ r => r.val = Fips204.useHint g.val hint.val x.val ⦄ := by
  unfold use_hint
  step with decompose_spec x g hx hg as ⟨high, low, hh, hl⟩
  have hg' : g.val = 95232 ∨ g.val = 261888 := by rcases hg with rfl | rfl <;> simp
  obtain ⟨hhbound, _, _⟩ := decompose_bounds x.val g.val hx hg'
  have hhbound' : high.val < (Fips204.q - 1) / (2*g.val) := by rwa [hh]
  have hh0 : hint = 0#u8 ↔ hint.val = 0 := by scalar_tac
  unfold Fips204.useHint
  rcases hg with rfl | rfl
  all_goals
    simp only [Fips204.q, show (261888#u32 = 95232#u32) = False by decide, ↓reduceIte] at *
    split
    · rename_i h
      simpa [hh0.mp h] using hh
    · rename_i h
      have hnot := mt hh0.mpr h
      step*
      all_goals simp_all [UScalar.eq_equiv, decide_toNat, U32.max, U32.numBits]
      all_goals split_ifs at * <;> omega

end qum.mldsa.arith
