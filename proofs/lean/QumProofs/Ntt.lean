import Qum.Funs
import QumProofs.Spec
import QumProofs.Arith
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

namespace qum.ntt

/-- The ZETAS table is ζ^BitRev7(i) (FIPS 203 §4.3), checked by kernel computation. -/
theorem zetas_spec : ∀ i < 128,
    (ZETAS.val[i]!).val < 3329 ∧ ((ZETAS.val[i]!).val : ZMod 3329) = Spec.zeta i := by
  unfold ZETAS
  decide +kernel

/-- The polynomial over Z_q represented by a Rust coefficient array. -/
def toPoly (f : Array U16 256#usize) : Spec.Poly := f.val.map (fun x => (x.val : ZMod 3329))

/-- All coefficients are canonical representatives (< q). -/
def Wf (f : Array U16 256#usize) : Prop := ∀ x ∈ f.val, x.val < 3329

theorem length_val (f : Array U16 256#usize) : f.val.length = 256 := by
  have := f.property; simp

theorem Wf_set {f : Array U16 256#usize} {i : Usize} {x : U16} (hf : Wf f) (hx : x.val < 3329) :
    Wf (f.set i x) := by
  intro y hy
  rw [Array.set_val_eq] at hy
  rcases List.mem_or_eq_of_mem_set hy with h | h
  · exact hf y h
  · exact h ▸ hx

theorem Wf_get {f : Array U16 256#usize} (hf : Wf f) (i : Nat) (h : i < f.val.length) :
    (f.val[i]).val < 3329 := hf _ (List.getElem_mem h)

theorem toPoly_set (f : Array U16 256#usize) (i : Usize) (x : U16) :
    toPoly (f.set i x) = (toPoly f).set i.val (x.val : ZMod 3329) := by
  simp [toPoly, List.map_set]

theorem toPoly_get (f : Array U16 256#usize) (i : Nat) (h : i < f.val.length) :
    (toPoly f)[i]! = ((f.val[i]).val : ZMod 3329) := by
  simp [toPoly, List.getElem?_eq_getElem h]

/-- One Rust iteration (read, butterfly, two writes) is one `Spec.ctStep`. -/
theorem toPoly_butterfly (f : Array U16 256#usize) (j k : Usize) (z : ZMod 3329) (x y : U16)
    (hk : j.val < k.val) (hk2 : k.val < 256)
    (hx : (x.val : ZMod 3329) = (f.val[j.val]'(by rw [length_val]; omega)).val +
      z * (f.val[k.val]'(by rw [length_val]; omega)).val)
    (hy : (y.val : ZMod 3329) = (f.val[j.val]'(by rw [length_val]; omega)).val -
      z * (f.val[k.val]'(by rw [length_val]; omega)).val) :
    toPoly ((f.set j x).set k y) = Spec.ctStep z (k.val - j.val) (toPoly f) j.val := by
  have hjk : j.val + (k.val - j.val) = k.val := by omega
  unfold Spec.ctStep
  dsimp only
  rw [hjk, toPoly_set, toPoly_set, toPoly_get _ _ (by rw [length_val]; omega),
    toPoly_get _ _ (by rw [length_val]; omega), ← hx, ← hy]
  exact List.set_comm _ _ (by omega)

/-- Innermost loop of `ntt` (FIPS 203 Alg. 9, lines 7–11), from index `j` on. -/
@[step]
theorem ntt_inner_spec (f : Array U16 256#usize) (len start : Usize) (zeta : U16) (j : Usize)
    (hf : Wf f) (hz : zeta.val < 3329) (hlen : start.val + 2 * len.val ≤ 256)
    (hj : start.val ≤ j.val) (hj2 : j.val ≤ start.val + len.val) :
    ntt_loop0_loop0_loop0 f len start zeta j ⦃ g =>
      Wf g ∧ toPoly g = (List.range' j.val (start.val + len.val - j.val)).foldl
        (Spec.ctStep (zeta.val : ZMod 3329) len.val) (toPoly f) ⦄ := by
  unfold ntt_loop0_loop0_loop0
  step*
  case ha => subst i1_post; exact Wf_get hf _ _
  case hb => subst i3_post; exact Wf_get hf _ _
  case hf => subst a_post f1_post; exact Wf_set (Wf_set hf x_post) x_post1
  case h2 =>
    have : start.val + len.val - j.val = 0 := by scalar_tac
    simp [this, hf]
  -- recursive case: the IH covers j+1.., this iteration is Spec.ctStep at j
  refine ⟨g_post, ?_⟩
  have hstep : toPoly a = Spec.ctStep (zeta.val : ZMod 3329) len.val (toPoly f) j.val := by
    have h := toPoly_butterfly f j i2 (zeta.val : ZMod 3329) x y (by scalar_tac) (by scalar_tac)
      (by rw [x_post2, i1_post, i3_post]) (by rw [x_post3, i1_post, i3_post])
    rwa [show i2.val - j.val = len.val by scalar_tac, ← f1_post, ← a_post] at h
  have hn : start.val + len.val - j.val = (start.val + len.val - j1.val) + 1 := by scalar_tac
  rw [g_post1, hn, List.range'_succ, List.foldl_cons, hstep, j1_post]
termination_by start.val + len.val - j.val
decreasing_by scalar_decr_tac

theorem zetas_length : ZETAS.val.length = 128 := by
  have h := ZETAS.property
  simp

theorem zeta_get (i : Nat) (h : i < 128) :
    (ZETAS.val[i]'(by rw [zetas_length]; exact h)).val < 3329 ∧
    ((ZETAS.val[i]'(by rw [zetas_length]; exact h)).val : ZMod 3329) = Spec.zeta i := by
  have := zetas_spec i h
  simpa [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < ZETAS.val.length by rw [zetas_length]; exact h)] using this

/-- Middle loop of `ntt` (Alg. 9, lines 4–12) for one `len = 128 / m`, from block `k` on. -/
theorem ntt_middle_spec (f : Array U16 256#usize) (i len start : Usize) (k m : Nat)
    (hf : Wf f) (hm : len.val * m = 128) (hstart : start.val = 2 * len.val * k) (hk : k ≤ m)
    (hi : i.val + (m - k) ≤ 128) :
    ntt_loop0_loop0 f i len start ⦃ g i' =>
      Wf g ∧ (toPoly g, i'.val) =
        (List.range' k (m - k)).foldl (Spec.nttBlock len.val) (toPoly f, i.val) ⦄ := by
  unfold ntt_loop0_loop0
  have hlen0 : 0 < len.val := by
    rcases Nat.eq_zero_or_pos len.val with h | h
    · simp [h] at hm
    · exact h
  split
  · rename_i hlt
    simp only [N] at hlt
    have h256 : 2 * len.val * m = 256 := by rw [Nat.mul_assoc, hm]
    have hkm : k < m := by
      have : 2 * len.val * k < 2 * len.val * m := by rw [h256, ← hstart]; scalar_tac
      exact Nat.lt_of_mul_lt_mul_left this
    have hi128 : i.val < 128 := by omega
    have hblk : start.val + 2 * len.val ≤ 256 := by
      have : 2 * len.val * (k + 1) ≤ 2 * len.val * m := Nat.mul_le_mul_left _ hkm
      rw [h256, Nat.mul_succ] at this
      omega
    obtain ⟨hz1, hz2⟩ := zeta_get i.val hi128
    step*
    case k => exact k + 1
    case hstart => rw [start1_post, i2_post, hstart]; ring
    case hk => omega
    case hi => omega
    -- this iteration is block k; the recursive call covers blocks k+1 ..
    refine ⟨g_post, ?_⟩
    have hb : Spec.nttBlock len.val (toPoly f, i.val) k = (toPoly f1, i1.val) := by
      unfold Spec.nttBlock Spec.ctBlock
      rw [f1_post1, i1_post, zeta_post, hz2, hstart, Nat.add_sub_cancel_left]
    have hn : m - k = (m - (k + 1)) + 1 := by omega
    rw [g_post1, hn, List.range'_succ, List.foldl_cons, hb]
  · -- start ≥ 256: all m blocks are done
    rename_i hge
    simp only [N] at hge
    have hkm : k = m := by
      have h256 : 2 * len.val * m = 256 := by rw [Nat.mul_assoc, hm]
      have : 2 * len.val * m ≤ 2 * len.val * k := by rw [h256, ← hstart]; scalar_tac
      have := Nat.le_of_mul_le_mul_left this (by omega)
      omega
    subst hkm
    simp [hf]
termination_by 256 - start.val
decreasing_by scalar_decr_tac

/-- The len values still to process after `l` layers, and the power-of-two
    facts the outer loop needs, checked for each of the 8 cases. -/
theorem layer_facts (l : Nat) (h : l < 7) :
    Spec.nttLens.drop l = 2 ^ (7 - l) :: Spec.nttLens.drop (l + 1) ∧
    2 ^ (7 - l) * 2 ^ l = 128 ∧ 2 ^ l + 2 ^ l ≤ 128 ∧ 128 / 2 ^ (7 - l) = 2 ^ l ∧
    2 ^ (7 - l) / 2 = 2 ^ (7 - (l + 1)) ∧ 2 ^ l + 2 ^ l = 2 ^ (l + 1) ∧ 2 ≤ 2 ^ (7 - l) := by
  interval_cases l <;> decide

/-- Running `n` blocks advances the zeta index by `n`. -/
theorem nttBlocks_snd (len : Nat) (p : Spec.Poly) (i k n : Nat) :
    ((List.range' k n).foldl (Spec.nttBlock len) (p, i)).2 = i + n := by
  induction n generalizing p i k with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons]
    simp only [Spec.nttBlock]
    rw [ih]; omega

/-- Outer loop of `ntt` (Alg. 9, line 3) after `l` layers: `len = 2^(7-l)`, `i = 2^l`. -/
theorem ntt_outer_spec (f : Array U16 256#usize) (i len : Usize) (l : Nat)
    (hf : Wf f) (hl : l ≤ 7) (hlen : len.val = 2 ^ (7 - l)) (hi : i.val = 2 ^ l) :
    ntt_loop0 f i len ⦃ g =>
      Wf g ∧ toPoly g = ((Spec.nttLens.drop l).foldl
        (fun fi len => Spec.nttLayer len fi) (toPoly f, i.val)).1 ⦄ := by
  unfold ntt_loop0
  split
  · rename_i hge
    have hl7 : l < 7 := by
      rcases Nat.lt_or_ge l 7 with h | h
      · exact h
      · have : l = 7 := by omega
        subst this; simp at hlen; scalar_tac
    obtain ⟨hdrop, hm, hi128, hdiv, hhalf, hnext, _⟩ := layer_facts l hl7
    have hm' : len.val * 2 ^ l = 128 := by rw [hlen]; exact hm
    have hi' : i.val + (2 ^ l - 0) ≤ 128 := by omega
    step with ntt_middle_spec f i len 0#usize 0 (2 ^ l) as ⟨f1, i1, hf1, hf1'⟩
    step as ⟨len1, hlen1⟩
    have hlen1' : len1.val = 2 ^ (7 - (l + 1)) := by rw [hlen1, hlen, hhalf]
    simp only [Nat.sub_zero] at hf1'
    have hi1 : i1.val = 2 ^ (l + 1) := by
      have := congrArg Prod.snd hf1'
      simp only [nttBlocks_snd] at this
      omega
    step with ntt_outer_spec f1 i1 len1 (l + 1) as ⟨g, hg, hg'⟩
    refine ⟨hg, ?_⟩
    -- layer `len` of the spec is exactly what the middle loop computed
    have hlayer : Spec.nttLayer len.val (toPoly f, i.val) = (toPoly f1, i1.val) := by
      unfold Spec.nttLayer
      rw [show 128 / len.val = 2 ^ l by rw [hlen, hdiv], List.range_eq_range', hf1']
    rw [hg', hdrop, List.foldl_cons, ← hlen, hlayer]
  · -- len < 2: all 7 layers are done
    rename_i hlt
    have hl7 : l = 7 := by
      rcases Nat.lt_or_ge l 7 with h | h
      · have := (layer_facts l h).2.2.2.2.2.2
        scalar_tac
      · omega
    subst hl7
    simp [Spec.nttLens, hf]
termination_by len.val
decreasing_by scalar_decr_tac

/-- **Main theorem.** On any array of canonical coefficients, the Rust `ntt`
    (src/ntt.rs) terminates without panicking, keeps the coefficients canonical,
    and computes exactly FIPS 203 Algorithm 9 over Z_q. -/
@[step]
theorem ntt_spec (f : Array U16 256#usize) (hf : Wf f) :
    ntt f ⦃ g => Wf g ∧ toPoly g = Spec.ntt (toPoly f) ⦄ := by
  unfold ntt
  step with ntt_outer_spec f 1#usize 128#usize 0 as ⟨g, hg, hg'⟩
  exact ⟨hg, by simpa [Spec.ntt] using hg'⟩

end qum.ntt

