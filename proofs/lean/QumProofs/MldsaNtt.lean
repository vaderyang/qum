import QumProofs.MldsaArith
import Mathlib.Tactic.IntervalCases

open Aeneas Aeneas.Std Result

namespace qum.mldsa.arith

abbrev Coefficients := Array U32 256#usize

def toPoly (a : Coefficients) : Fips204.Poly := (a.val.map (·.val)).toArray

def Canonical (a : Coefficients) : Prop := ∀ x ∈ a.val, x.val < Fips204.q

theorem canonical_get {a : Coefficients} (ha : Canonical a) (i : Nat) (hi : i < a.val.length) :
    a.val[i].val < Fips204.q := ha _ (List.getElem_mem hi)

theorem canonical_set {a : Coefficients} (ha : Canonical a) (j : Usize) (x : U32)
    (hx : x.val < Fips204.q) : Canonical (a.set j x) := by
  intro y hy
  rw [Array.set_val_eq] at hy
  rcases List.mem_or_eq_of_mem_set hy with h | h
  · exact ha y h
  · exact h ▸ hx

@[simp] theorem poly_size (a : Coefficients) : (toPoly a).size = 256 := by simp [toPoly]

theorem poly_get (a : Coefficients) (j : Nat) (hj : j < a.val.length) :
    (toPoly a)[j]! = a.val[j].val := by
  simp [toPoly, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem poly_set (a : Coefficients) (j : Usize) (x : U32) :
    toPoly (a.set j x) = (toPoly a).set! j.val x.val := by
  apply _root_.Array.toList_inj.1
  simp [toPoly, Array.set_val_eq, List.map_set]

private theorem group_fold_next (inverse : Bool) (a ap out : Coefficients) (s l z : Nat)
    (j k : Usize) (hj : j.val < s + l) (hk : k.val = j.val + 1)
    (hp : toPoly ap = Fips204.groupStep inverse l z (toPoly a) j.val)
    (ho : toPoly out = (List.range' k.val (s+l-k.val)).foldl
      (Fips204.groupStep inverse l z) (toPoly ap)) :
    toPoly out = (List.range' j.val (s+l-j.val)).foldl
      (Fips204.groupStep inverse l z) (toPoly a) := by
  rw [ho, hp, show s+l-j.val = (s+l-k.val) + 1 by omega, List.range'_succ,
    List.foldl_cons, hk]

private theorem forward_group (a : Coefficients) (s l : Usize) (z : U32) (j : Usize)
    (ha : Canonical a) (hz : z.val < Fips204.q)
    (hl : s.val + 2*l.val ≤ 256) (hj : j.val ≤ s.val+l.val) :
    ntt_group_loop a s l z j ⦃ out => Canonical out ∧
      toPoly out = (List.range' j.val (s.val+l.val-j.val)).foldl
        (Fips204.groupStep false l.val z.val) (toPoly a) ⦄ := by
  unfold ntt_group_loop
  step as ⟨stop, hstop⟩
  split
  · rename_i hlt
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    have hb' : b.val < Fips204.q := by rw [hb]; exact canonical_get ha _ _
    step with mul_q_spec z b hz hb' as ⟨t, ht, ht'⟩
    step as ⟨x, hx⟩
    have hx' : x.val < Fips204.q := by rw [hx]; exact canonical_get ha _ _
    step with add_q_spec x t hx' ht' as ⟨lo, hlo, hlo'⟩
    step as ⟨b1, hb1⟩
    step with sub_q_spec x t hx' ht' as ⟨hi, hhi, hhi'⟩
    step as ⟨b2, hb2⟩
    step as ⟨j1, hj1⟩
    have hb2wf : Canonical b2 := by rw [hb2, hb1]; exact canonical_set (canonical_set ha _ _ hlo') _ _ hhi'
    step with forward_group b2 s l z j1 hb2wf hz hl (by scalar_tac) as ⟨out, hw, ho⟩
    refine ⟨hw, group_fold_next false a b2 out s.val l.val z.val j j1 (by scalar_tac) hj1 ?_ ho⟩
    rw [hb2, hb1, poly_set, poly_set, Fips204.groupStep]
    simp only [Fips204.butterfly, Bool.false_eq_true, ↓reduceIte, Fips204.ctButterfly]
    rw [← hk, poly_get, poly_get, ← hx, ← hb, ← ht, ← hlo, ← hhi] <;> scalar_tac
  · have hzero : s.val+l.val-j.val = 0 := by scalar_tac
    simp [ha, hzero]
termination_by s.val+l.val-j.val
decreasing_by scalar_decr_tac

private theorem inverse_group (a : Coefficients) (s l : Usize) (z : U32) (j : Usize)
    (ha : Canonical a) (hz : z.val < Fips204.q)
    (hl : s.val + 2*l.val ≤ 256) (hj : j.val ≤ s.val+l.val) :
    ntt_inv_group_loop a s l z j ⦃ out => Canonical out ∧
      toPoly out = (List.range' j.val (s.val+l.val-j.val)).foldl
        (Fips204.groupStep true l.val z.val) (toPoly a) ⦄ := by
  unfold ntt_inv_group_loop
  step as ⟨stop, hstop⟩
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨k, hk⟩
    step as ⟨y, hy⟩
    have hx' : x.val < Fips204.q := by rw [hx]; exact canonical_get ha _ _
    have hy' : y.val < Fips204.q := by rw [hy]; exact canonical_get ha _ _
    step with add_q_spec x y hx' hy' as ⟨lo, hlo, hlo'⟩
    step as ⟨b1, hb1⟩
    step with sub_q_spec x y hx' hy' as ⟨t, ht, ht'⟩
    step with mul_q_spec z t hz ht' as ⟨hi, hhi, hhi'⟩
    step as ⟨b2, hb2⟩
    step as ⟨j1, hj1⟩
    have hb2wf : Canonical b2 := by rw [hb2, hb1]; exact canonical_set (canonical_set ha _ _ hlo') _ _ hhi'
    step with inverse_group b2 s l z j1 hb2wf hz hl (by scalar_tac) as ⟨out, hw, ho⟩
    refine ⟨hw, group_fold_next true a b2 out s.val l.val z.val j j1 (by scalar_tac) hj1 ?_ ho⟩
    rw [hb2, hb1, poly_set, poly_set, Fips204.groupStep]
    simp only [Fips204.butterfly, ↓reduceIte, Fips204.gsButterfly]
    rw [← hk, poly_get, poly_get, ← hx, ← hy, ← ht, ← hlo, ← hhi] <;> scalar_tac
  · have hzero : s.val+l.val-j.val = 0 := by scalar_tac
    simp [ha, hzero]
termination_by s.val+l.val-j.val
decreasing_by scalar_decr_tac

@[step] theorem ntt_group_spec (a : Coefficients) (s l : Usize) (z : U32)
    (ha : Canonical a) (hz : z.val < Fips204.q) (hl : s.val + 2*l.val ≤ 256) :
    ntt_group a s l z ⦃ out => Canonical out ∧
      toPoly out = Fips204.group false l.val s.val z.val (toPoly a) ⦄ := by
  simpa [Fips204.group] using forward_group a s l z s ha hz hl (by omega)

@[step] theorem ntt_inv_group_spec (a : Coefficients) (s l : Usize) (z : U32)
    (ha : Canonical a) (hz : z.val < Fips204.q) (hl : s.val + 2*l.val ≤ 256) :
    ntt_inv_group a s l z ⦃ out => Canonical out ∧
      toPoly out = Fips204.group true l.val s.val z.val (toPoly a) ⦄ := by
  simpa [Fips204.group] using inverse_group a s l z s ha hz hl (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Appendix B's twiddles have the specified order and are all nonzero residues. -/
theorem zetas_spec : ZETAS.val.map (·.val) = Fips204.zetas.toList ∧
    ∀ x ∈ ZETAS.val, 0 < x.val ∧ x.val < Fips204.q := by
  unfold ZETAS
  decide +kernel

private theorem twiddle (i : Nat) (hi : i < ZETAS.val.length) :
    0 < ZETAS.val[i].val ∧ ZETAS.val[i].val < Fips204.q ∧
    ZETAS.val[i].val = Fips204.zetas[i]! := by
  have hw := zetas_spec.2 _ (List.getElem_mem hi)
  have he := congrArg (fun xs : List Nat => xs[i]!) zetas_spec.1
  refine ⟨hw.1, hw.2, ?_⟩
  simp only [_root_.Array.getElem!_toList] at he
  rw [← he]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem block_bounds (len start b groups : Nat)
    (hlen : len * groups = 128) (hs : start = 2 * len * b) (h : start < 256) :
    b < groups ∧ start + 2 * len ≤ 256 ∧ groups ≤ 128 := by
  have hl : 0 < len := Nat.pos_of_ne_zero (by rintro rfl; simp at hlen)
  have he : 2 * len * groups = 256 := by rw [Nat.mul_assoc, hlen]
  have hpos : 2 * len * b < 2 * len * groups := by rwa [he, ← hs]
  have hb : b < groups := Nat.lt_of_mul_lt_mul_left hpos
  have hb' := Nat.mul_le_mul_left (2 * len) hb
  rw [Nat.mul_succ, he, ← hs] at hb'
  have hg : groups ≤ 128 := by
    calc
      groups = 1 * groups := by simp
      _ ≤ len * groups := Nat.mul_le_mul_right _ hl
      _ = 128 := hlen
  exact ⟨hb, hb', hg⟩

private theorem block_end (len start b groups : Nat)
    (hlen : len * groups = 128) (hs : start = 2 * len * b)
    (hb : b ≤ groups) (h : 256 ≤ start) : b = groups := by
  have hl : 0 < 2 * len := by
    have : len ≠ 0 := by rintro rfl; simp at hlen
    omega
  have he : 2 * len * groups = 256 := by rw [Nat.mul_assoc, hlen]
  exact Nat.le_antisymm hb (Nat.le_of_mul_le_mul_left (by rwa [he, ← hs]) hl)

private theorem group_count (len groups : Nat) (h : len * groups = 128) :
    Fips204.n / (2 * len) = groups := by
  have hl : 0 < 2 * len := by
    have : len ≠ 0 := by rintro rfl; simp at h
    omega
  have e : Fips204.n = 2 * len * groups := by rw [Fips204.n, Nat.mul_assoc, h]
  rw [e, Nat.mul_comm, Nat.mul_div_cancel _ hl]

private theorem forward_layer (a : Coefficients) (m len start : Usize) (b groups : Nat)
    (ha : Canonical a) (hl : len.val * groups = 128) (hs : start.val = 2 * len.val * b)
    (hb : b ≤ groups) (hm : m.val + 1 = groups + b) :
    ntt_loop0_loop0 a m len start ⦃ out m' => Canonical out ∧
      m'.val + 1 = 2 * groups ∧ toPoly out =
        (List.range' b (groups-b)).foldl (Fips204.layerStep false len.val) (toPoly a) ⦄ := by
  unfold ntt_loop0_loop0
  split
  · rename_i hlt
    simp only [N] at hlt
    have ⟨hbg, hgroup, hg⟩ := block_bounds len.val start.val b groups hl hs (by scalar_tac)
    have hlpos : 0 < len.val := Nat.pos_of_ne_zero (by rintro hz; simp [hz] at hl)
    step as ⟨mi, hmi⟩
    have hlen : mi.val < ZETAS.val.length := by simp; omega
    step as ⟨z, hz⟩
    have ⟨_, hzw, hzt⟩ := twiddle mi.val hlen
    step with ntt_group_spec a start len z ha (by simpa [hz] using hzw) hgroup
      as ⟨ap, hap, hpoly⟩
    step as ⟨stride, hstride⟩
    step as ⟨next, hnext⟩
    have hn : next.val = 2 * len.val * (b+1) := by rw [hnext, hs, hstride]; ring
    step with forward_layer ap mi len next (b+1) groups hap hl hn (by omega) (by omega)
      as ⟨out, mi', hw, hidx, hout⟩
    refine ⟨hw, hidx, ?_⟩
    have hstep : Fips204.layerStep false len.val (toPoly a) b = toPoly ap := by
      rw [hpoly, Fips204.layerStep, group_count _ _ hl, ← hs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hz, hzt, show mi.val = groups+b by omega]
    rw [hout, show groups-b = (groups-(b+1))+1 by omega, List.range'_succ, List.foldl_cons, hstep]
  · rename_i hge
    simp only [N] at hge
    have he := block_end len.val start.val b groups hl hs hb (by scalar_tac)
    subst b
    simp [ha]
    omega
termination_by 256 - start.val
decreasing_by scalar_decr_tac

private theorem inverse_layer (a : Coefficients) (m len start : Usize) (b groups : Nat)
    (ha : Canonical a) (hl : len.val * groups = 128) (hs : start.val = 2 * len.val * b)
    (hb : b ≤ groups) (hm : m.val = 2 * groups - b) :
    ntt_inv_loop0_loop0 a m len start ⦃ out m' => Canonical out ∧
      m'.val = groups ∧ toPoly out =
        (List.range' b (groups-b)).foldl (Fips204.layerStep true len.val) (toPoly a) ⦄ := by
  unfold ntt_inv_loop0_loop0
  split
  · rename_i hlt
    simp only [N] at hlt
    have ⟨hbg, hgroup, hg⟩ := block_bounds len.val start.val b groups hl hs (by scalar_tac)
    have hlpos : 0 < len.val := Nat.pos_of_ne_zero (by rintro hz; simp [hz] at hl)
    have hmpos : 1 ≤ m.val := by omega
    step as ⟨mi, hmi, _⟩
    have hlen : mi.val < ZETAS.val.length := by simp; omega
    step as ⟨z, hz⟩
    have ⟨hzp, hzw, hzt⟩ := twiddle mi.val hlen
    have hzp' : 0 < z.val := by simpa [hz] using hzp
    have hzw' : z.val < Q.val := by simpa [hz, Q, Fips204.q] using hzw
    have hq : Q.val = Fips204.q := by simp [Q, Fips204.q]
    step as ⟨zneg, hzneg, _⟩
    step with ntt_inv_group_spec a start len zneg ha
      (by rw [hzneg, hq]; rw [hq] at hzw'; omega) hgroup
      as ⟨ap, hap, hpoly⟩
    step as ⟨stride, hstride⟩
    step as ⟨next, hnext⟩
    have hn : next.val = 2 * len.val * (b+1) := by rw [hnext, hs, hstride]; ring
    step with inverse_layer ap mi len next (b+1) groups hap hl hn (by omega) (by omega)
      as ⟨out, mi', hw, hidx, hout⟩
    refine ⟨hw, hidx, ?_⟩
    have hstep : Fips204.layerStep true len.val (toPoly a) b = toPoly ap := by
      rw [hpoly, Fips204.layerStep, group_count _ _ hl, ← hs]
      simp only [ite_true]
      rw [hzneg, hq, hz, hzt, show mi.val = 2*groups-1-b by omega]
    rw [hout, show groups-b = (groups-(b+1))+1 by omega, List.range'_succ, List.foldl_cons, hstep]
  · rename_i hge
    simp only [N] at hge
    have he := block_end len.val start.val b groups hl hs hb (by scalar_tac)
    subst b
    simp [ha]
    omega
termination_by 256 - start.val
decreasing_by scalar_decr_tac

private def forwardLengths : List Nat := [128, 64, 32, 16, 8, 4, 2, 1]
private def inverseLengths : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]

private theorem forward_facts (d : Nat) (hd : d < 8) :
    0 < 128 / 2^d ∧ (128 / 2^d) * 2^d = 128 ∧ (128 / 2^d) / 2 = 128 / 2^(d+1) ∧
    2 * 2^d = 2^(d+1) ∧ forwardLengths.drop d = (128 / 2^d) :: forwardLengths.drop (d+1) := by
  interval_cases d <;> decide

private theorem inverse_facts (d : Nat) (hd : d < 8) :
    2^d < 256 ∧ 2^d * (128 / 2^d) = 128 ∧ 2 * 2^d = 2^(d+1) ∧
    128 / 2^d = 256 / 2^(d+1) ∧ inverseLengths.drop d = 2^d :: inverseLengths.drop (d+1) := by
  interval_cases d <;> decide

private theorem forward_outer (a : Coefficients) (m len : Usize) (d : Nat)
    (ha : Canonical a) (hd : d ≤ 8) (hl : len.val = 128 / 2^d) (hm : m.val+1 = 2^d) :
    ntt_loop0 a m len ⦃ out => Canonical out ∧ toPoly out =
      (forwardLengths.drop d).foldl (fun a len => Fips204.layer false len a) (toPoly a) ⦄ := by
  unfold ntt_loop0
  split
  · rename_i hpos
    have hd' : d < 8 := by
      by_contra h
      have he : d = 8 := by omega
      subst d
      simp at hl
      scalar_tac
    obtain ⟨_, hdiv, hhalf, hm', hdrop⟩ := forward_facts d hd'
    have hlen : len.val * 2^d = 128 := by rwa [hl]
    step with forward_layer a m len 0#usize 0 (2^d) ha hlen (by simp) (by omega)
      (by simpa using hm) as ⟨ap, mi, hap, hmi, hpoly⟩
    have hpoly' : toPoly ap = Fips204.layer false len.val (toPoly a) := by
      simpa [Fips204.layer, group_count _ _ hlen, List.range_eq_range'] using hpoly
    step as ⟨len', hlen'⟩
    step with forward_outer ap mi len' (d+1) hap (by omega) (by rw [hlen', hl, hhalf])
      (hmi.trans hm') as ⟨out, hw, ho⟩
    exact ⟨hw, by rw [ho, hdrop, List.foldl_cons, ← hl, hpoly']⟩
  · rename_i hstop
    have he : d = 8 := by
      by_contra h
      have hd' : d < 8 := by omega
      have := (forward_facts d hd').1
      scalar_tac
    subst d
    simp [ha, forwardLengths]
termination_by 8 - d
decreasing_by omega

private theorem inverse_outer (a : Coefficients) (m len : Usize) (d : Nat)
    (ha : Canonical a) (hd : d ≤ 8) (hl : len.val = 2^d) (hm : m.val = 256 / 2^d) :
    ntt_inv_loop0 a m len ⦃ out => Canonical out ∧ toPoly out =
      (inverseLengths.drop d).foldl (fun a len => Fips204.layer true len a) (toPoly a) ⦄ := by
  unfold ntt_inv_loop0
  split
  · rename_i hlt
    simp only [N] at hlt
    have hd' : d < 8 := by
      by_contra h
      have he : d = 8 := by omega
      subst d
      simp at hl
      scalar_tac
    obtain ⟨_, hprod, hdouble, hm', hdrop⟩ := inverse_facts d hd'
    have hlen : len.val * (128 / 2^d) = 128 := by rwa [hl]
    have hindex : m.val = 2 * (128 / 2^d) := by
      have hg : 0 < 2^d := by positivity
      have he : 256 = 2^d * (2 * (128 / 2^d)) := by
        calc
          256 = 2 * (2^d * (128 / 2^d)) := by rw [hprod]
          _ = _ := by ring
      rw [hm, he, Nat.mul_comm (2^d), Nat.mul_div_cancel _ hg]
    step with inverse_layer a m len 0#usize 0 (128 / 2^d) ha hlen (by simp) (by omega)
      (by simpa using hindex) as ⟨ap, mi, hap, hmi, hpoly⟩
    have hpoly' : toPoly ap = Fips204.layer true len.val (toPoly a) := by
      simpa [Fips204.layer, group_count _ _ hlen, List.range_eq_range'] using hpoly
    step as ⟨len', hlen'⟩
    step with inverse_outer ap mi len' (d+1) hap (by omega)
      (by rw [hlen', hl, Nat.mul_comm, hdouble]) (hmi.trans hm') as ⟨out, hw, ho⟩
    exact ⟨hw, by rw [ho, hdrop, List.foldl_cons, ← hl, hpoly']⟩
  · rename_i hstop
    simp only [N] at hstop
    have he : d = 8 := by
      by_contra h
      have hd' : d < 8 := by omega
      have := (inverse_facts d hd').1
      scalar_tac
    subst d
    simp [ha, inverseLengths]
termination_by 8 - d
decreasing_by omega

set_option maxRecDepth 8192 in
/-- FIPS 204 Algorithm 41 preserves canonical residues and agrees with NTT. -/
@[step] theorem ntt_spec (a : Coefficients) (ha : Canonical a) :
    ntt a ⦃ out => Canonical out ∧ toPoly out = Fips204.ntt (toPoly a) ⦄ := by
  unfold ntt
  simpa only [Fips204.ntt, forwardLengths, List.drop_zero] using
    forward_outer a 0#usize 128#usize 0 ha (by decide) (by decide) (by decide)

private theorem scale_loop (a : Coefficients) (j : Usize) (ha : Canonical a) :
    ntt_inv_loop1 a j ⦃ out => Canonical out ∧ ∀ k < 256,
      (toPoly out)[k]! = if k < j.val then (toPoly a)[k]!
        else Fips204.mul 8347681 (toPoly a)[k]! ⦄ := by
  unfold ntt_inv_loop1
  split
  · rename_i hlt
    simp only [N] at hlt
    step as ⟨x, hx⟩
    have hxw : x.val < Fips204.q := by rw [hx]; apply canonical_get ha
    step with mul_q_spec 8347681#u32 x (by decide) hxw as ⟨r, hr, hrw⟩
    step as ⟨ap, hap⟩
    step as ⟨j1, hj⟩
    have hapw : Canonical ap := by rw [hap]; exact canonical_set ha j r hrw
    step with scale_loop ap j1 hapw as ⟨out, hw, ho⟩
    refine ⟨hw, ?_⟩
    intro k hk
    rw [ho k hk, hj, hap, poly_set]
    by_cases he : k = j.val
    · subst k
      have hbound : j.val < (toPoly a).size := by simp; scalar_tac
      rw [_root_.Array.getElem!_set!_self _ _ _ hbound]
      simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, hr, hx]
      rw [poly_get]
    · rw [_root_.Array.getElem!_set!_ne _ _ _ _ (Ne.symm he)]
      have hiff : k < j.val + 1 ↔ k < j.val := by omega
      simp only [hiff]
  · rename_i hge
    simp only [N] at hge
    simp only [WP.spec_ok]
    refine ⟨ha, ?_⟩
    intro k hk
    have hlt : k < j.val := by scalar_tac
    simp [hlt]
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

set_option maxRecDepth 8192 in
/-- FIPS 204 Algorithm 42, including the final inverse-256 scaling. -/
@[step] theorem ntt_inv_spec (a : Coefficients) (ha : Canonical a) :
    ntt_inv a ⦃ out => Canonical out ∧ toPoly out = Fips204.nttInv (toPoly a) ⦄ := by
  unfold ntt_inv
  rw [N]
  step with inverse_outer a 256#usize 1#usize 0 ha (by decide) (by decide) (by decide)
    as ⟨ap, haw, hp⟩
  step with scale_loop ap 0#usize haw as ⟨out, hw, ho⟩
  refine ⟨hw, ?_⟩
  have he : toPoly ap =
      inverseLengths.foldl (fun a len => Fips204.layer true len a) (toPoly a) := by
    simpa only [List.drop_zero] using hp
  unfold Fips204.nttInv
  change toPoly out = (inverseLengths.foldl (fun a len => Fips204.layer true len a)
    (toPoly a)).map (Fips204.mul 8347681)
  rw [← he]
  apply _root_.Array.ext
  · simp
  · intro k hk₁ hk₂
    have hk : k < (toPoly ap).size := by simpa using hk₁
    have hh := ho k (by simpa using hk₁)
    simpa only [getElem!_pos (toPoly out) k hk₁, getElem!_pos (toPoly ap) k hk,
      show (0#usize).val = 0 by rfl, Nat.not_lt_zero, ↓reduceIte, _root_.Array.getElem_map] using hh

end qum.mldsa.arith
