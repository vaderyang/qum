import QumProofs.Ntt
open Aeneas Aeneas.Std Result

namespace qum.ntt

/-- One Rust iteration of `ntt_inv`'s inner loop is one `Spec.gsStep`. -/
theorem toPoly_gs (f : Array U16 256#usize) (j k : Usize) (z : ZMod 3329) (x y : U16)
    (hk : j.val < k.val) (hk2 : k.val < 256)
    (hx : (x.val : ZMod 3329) = (f.val[j.val]'(by rw [length_val]; omega)).val +
      (f.val[k.val]'(by rw [length_val]; omega)).val)
    (hy : (y.val : ZMod 3329) = z * ((f.val[k.val]'(by rw [length_val]; omega)).val -
      (f.val[j.val]'(by rw [length_val]; omega)).val)) :
    toPoly ((f.set j x).set k y) = Spec.gsStep z (k.val - j.val) (toPoly f) j.val := by
  have hjk : j.val + (k.val - j.val) = k.val := by omega
  unfold Spec.gsStep
  dsimp only
  rw [hjk, toPoly_set, toPoly_set, toPoly_get _ _ (by rw [length_val]; omega),
    toPoly_get _ _ (by rw [length_val]; omega), ← hx, ← hy]

/-- Innermost loop of `ntt_inv` (FIPS 203 Alg. 10, lines 7–11), from index `j` on. -/
@[step]
theorem ntt_inv_inner_spec (f : Array U16 256#usize) (len start : Usize) (zeta : U16)
    (j : Usize) (hf : Wf f) (hz : zeta.val < 3329) (hlen : start.val + 2 * len.val ≤ 256)
    (hj : start.val ≤ j.val) (hj2 : j.val ≤ start.val + len.val) :
    ntt_inv_loop0_loop0_loop0 f len start zeta j ⦃ g =>
      Wf g ∧ toPoly g = (List.range' j.val (start.val + len.val - j.val)).foldl
        (Spec.gsStep (zeta.val : ZMod 3329) len.val) (toPoly f) ⦄ := by
  unfold ntt_inv_loop0_loop0_loop0
  step*
  case ha => subst i1_post; exact Wf_get hf _ _
  case hb => subst i3_post; exact Wf_get hf _ _
  case hf => subst a_post f1_post; exact Wf_set (Wf_set hf x_post) x_post1
  case h2 =>
    have : start.val + len.val - j.val = 0 := by scalar_tac
    simp [this, hf]
  refine ⟨g_post, ?_⟩
  have hstep : toPoly a = Spec.gsStep (zeta.val : ZMod 3329) len.val (toPoly f) j.val := by
    have h := toPoly_gs f j i2 (zeta.val : ZMod 3329) x y (by scalar_tac) (by scalar_tac)
      (by rw [x_post2, i1_post, i3_post]) (by rw [x_post3, i1_post, i3_post])
    rwa [show i2.val - j.val = len.val by scalar_tac, ← f1_post, ← a_post] at h
  have hn : start.val + len.val - j.val = (start.val + len.val - j1.val) + 1 := by scalar_tac
  rw [g_post1, hn, List.range'_succ, List.foldl_cons, hstep, j1_post]
termination_by start.val + len.val - j.val
decreasing_by scalar_decr_tac

/-- Middle loop of `ntt_inv` (Alg. 10, lines 4–12) for one `len = 128 / m`,
    from block `k` on. `m - k ≤ i` guarantees `i - 1` never underflows. -/
theorem ntt_inv_middle_spec (f : Array U16 256#usize) (i len start : Usize) (k m : Nat)
    (hf : Wf f) (hm : len.val * m = 128) (hstart : start.val = 2 * len.val * k) (hk : k ≤ m)
    (hi : m - k ≤ i.val) (hi' : i.val < 128) :
    ntt_inv_loop0_loop0 f i len start ⦃ g i' =>
      Wf g ∧ (toPoly g, i'.val) =
        (List.range' k (m - k)).foldl (Spec.invBlock len.val) (toPoly f, i.val) ⦄ := by
  unfold ntt_inv_loop0_loop0
  have hlen0 : 0 < len.val := by
    rcases Nat.eq_zero_or_pos len.val with h | h
    · simp [h] at hm
    · exact h
  have h256 : 2 * len.val * m = 256 := by rw [Nat.mul_assoc, hm]
  split
  · rename_i hlt
    simp only [N] at hlt
    have hkm : k < m := by
      have : 2 * len.val * k < 2 * len.val * m := by rw [h256, ← hstart]; scalar_tac
      exact Nat.lt_of_mul_lt_mul_left this
    have hblk : start.val + 2 * len.val ≤ 256 := by
      have : 2 * len.val * (k + 1) ≤ 2 * len.val * m := Nat.mul_le_mul_left _ hkm
      rw [h256, Nat.mul_succ] at this
      omega
    obtain ⟨hz1, hz2⟩ := zeta_get i.val hi'
    step*
    case k => exact k + 1
    case hstart => rw [start1_post, i2_post, hstart]; ring
    case hk => omega
    case hi => omega
    refine ⟨g_post, ?_⟩
    have hb : Spec.invBlock len.val (toPoly f, i.val) k = (toPoly f1, i1.val) := by
      unfold Spec.invBlock Spec.gsBlock
      rw [f1_post1, i1_post, zeta_post, hz2, hstart, Nat.add_sub_cancel_left]
    have hn : m - k = (m - (k + 1)) + 1 := by omega
    rw [g_post1, hn, List.range'_succ, List.foldl_cons, hb]
  · rename_i hge
    simp only [N] at hge
    have hkm : k = m := by
      have : 2 * len.val * m ≤ 2 * len.val * k := by rw [h256, ← hstart]; scalar_tac
      have := Nat.le_of_mul_le_mul_left this (by omega)
      omega
    subst hkm
    simp [hf]
termination_by 256 - start.val
decreasing_by scalar_decr_tac

/-- Running `n` blocks of `ntt_inv` lowers the zeta index by `n`. -/
theorem invBlocks_snd (len : Nat) (p : Spec.Poly) (i k n : Nat) :
    ((List.range' k n).foldl (Spec.invBlock len) (p, i)).2 = i - n := by
  induction n generalizing p i k with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons]
    simp only [Spec.invBlock]
    rw [ih]; omega

/-- Power-of-two facts for the outer loop of `ntt_inv` after `l` layers
    (`len = 2^(l+1)`, `i = 2^(7-l) - 1`), checked for each case. -/
theorem inv_layer_facts (l : Nat) (h : l < 7) :
    Spec.invLens.drop l = 2 ^ (l + 1) :: Spec.invLens.drop (l + 1) ∧
    2 ^ (l + 1) * 2 ^ (6 - l) = 128 ∧ 2 ^ (6 - l) ≤ 2 ^ (7 - l) - 1 ∧ 2 ^ (7 - l) - 1 < 128 ∧
    128 / 2 ^ (l + 1) = 2 ^ (6 - l) ∧ 2 ^ (l + 1) * 2 = 2 ^ (l + 1 + 1) ∧
    2 ^ (7 - l) - 1 - 2 ^ (6 - l) = 2 ^ (7 - (l + 1)) - 1 ∧ 2 ^ (l + 1) ≤ 128 := by
  interval_cases l <;> decide

/-- Outer loop of `ntt_inv` (Alg. 10, line 3) after `l` layers. -/
theorem ntt_inv_outer_spec (f : Array U16 256#usize) (i len : Usize) (l : Nat)
    (hf : Wf f) (hl : l ≤ 7) (hlen : len.val = 2 ^ (l + 1)) (hi : i.val = 2 ^ (7 - l) - 1) :
    ntt_inv_loop0 f i len ⦃ g =>
      Wf g ∧ toPoly g = ((Spec.invLens.drop l).foldl
        (fun fi len => Spec.invLayer len fi) (toPoly f, i.val)).1 ⦄ := by
  unfold ntt_inv_loop0
  split
  · rename_i hle
    have hl7 : l < 7 := by
      rcases Nat.lt_or_ge l 7 with h | h
      · exact h
      · have : l = 7 := by omega
        subst this; simp at hlen; scalar_tac
    obtain ⟨hdrop, hm, hmi, hi128, hdiv, hdouble, hnext, _⟩ := inv_layer_facts l hl7
    have hm' : len.val * 2 ^ (6 - l) = 128 := by rw [hlen]; exact hm
    have hmi' : 2 ^ (6 - l) - 0 ≤ i.val := by omega
    have hi128' : i.val < 128 := by omega
    step with ntt_inv_middle_spec f i len 0#usize 0 (2 ^ (6 - l)) as ⟨f1, i1, hf1, hf1'⟩
    step as ⟨len1, hlen1⟩
    have hlen1' : len1.val = 2 ^ (l + 1 + 1) := by rw [hlen1, hlen, hdouble]
    simp only [Nat.sub_zero] at hf1'
    have hi1 : i1.val = 2 ^ (7 - (l + 1)) - 1 := by
      have := congrArg Prod.snd hf1'
      simp only [invBlocks_snd] at this
      rw [this, hi, hnext]
    step with ntt_inv_outer_spec f1 i1 len1 (l + 1) as ⟨g, hg, hg'⟩
    refine ⟨hg, ?_⟩
    have hlayer : Spec.invLayer len.val (toPoly f, i.val) = (toPoly f1, i1.val) := by
      unfold Spec.invLayer
      rw [show 128 / len.val = 2 ^ (6 - l) by rw [hlen, hdiv], List.range_eq_range', hf1']
    rw [hg', hdrop, List.foldl_cons, ← hlen, hlayer]
  · -- len > 128: all 7 layers are done
    rename_i hgt
    have hl7 : l = 7 := by
      rcases Nat.lt_or_ge l 7 with h | h
      · have := (inv_layer_facts l h).2.2.2.2.2.2.2
        scalar_tac
      · omega
    subst hl7
    simp [Spec.invLens, hf]
termination_by 7 - l
decreasing_by omega

/-- Overwriting position `j` with `g l[j]` moves the boundary of a
    "map `g` from position j on" by one. -/
theorem take_set_map_drop {α : Type} (l : List α) (g : α → α) (j : Nat) (h : j < l.length) :
    (l.set j (g l[j])).take (j + 1) ++ ((l.set j (g l[j])).drop (j + 1)).map g =
      l.take j ++ (l.drop j).map g := by
  induction l generalizing j with
  | nil => simp at h
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      simp only [List.getElem_cons_succ, List.set_cons_succ, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append, ih j h]

/-- Final loop of `ntt_inv` (Alg. 10, line 14: `f ← f · 3303`), from index `j` on. -/
@[step]
theorem ntt_inv_scale_spec (f : Array U16 256#usize) (j : Usize) (hf : Wf f)
    (hj : j.val ≤ 256) :
    ntt_inv_loop1 f j ⦃ g =>
      Wf g ∧ toPoly g = (toPoly f).take j.val ++ ((toPoly f).drop j.val).map (· * 3303) ⦄ := by
  unfold ntt_inv_loop1
  split
  · rename_i hlt
    simp only [N] at hlt
    have hjl : j.val < f.val.length := by rw [length_val]; scalar_tac
    have hfj := Wf_get hf j.val hjl
    step*
    case hf => rw [a_post]; exact Wf_set hf (by omega)
    refine ⟨g_post, ?_⟩
    have hjp : j.val < (toPoly f).length := by simp [toPoly, length_val]; scalar_tac
    have hset : toPoly a = (toPoly f).set j.val ((toPoly f)[j.val] * 3303) := by
      rw [a_post, toPoly_set, i3_post, ZMod.natCast_mod, i2_post, i1_post]
      simp [toPoly, i_post]
    rw [g_post1, hset, j1_post]
    exact take_set_map_drop (toPoly f) (· * 3303) j.val hjp
  · rename_i hge
    simp only [N] at hge
    have : j.val = 256 := by scalar_tac
    simp [this, hf, toPoly]
termination_by 256 - j.val
decreasing_by scalar_decr_tac

/-- **Main theorem.** On any array of canonical coefficients, the Rust `ntt_inv`
    (src/ntt.rs) terminates without panicking, keeps the coefficients canonical,
    and computes exactly FIPS 203 Algorithm 10 over Z_q. -/
@[step]
theorem ntt_inv_spec (f : Array U16 256#usize) (hf : Wf f) :
    ntt_inv f ⦃ g => Wf g ∧ toPoly g = Spec.nttInv (toPoly f) ⦄ := by
  unfold ntt_inv
  have h2 : (2#usize).val = 2 ^ (0 + 1) := by simp
  have h127 : (127#usize).val = 2 ^ (7 - 0) - 1 := by simp
  step with ntt_inv_outer_spec f 127#usize 2#usize 0 hf (by omega) h2 h127 as ⟨f1, hf1, hf1'⟩
  step with ntt_inv_scale_spec f1 0#usize as ⟨g, hg, hg'⟩
  refine ⟨hg, ?_⟩
  rw [hg', List.take_zero, List.drop_zero, List.nil_append, hf1', List.drop_zero]
  unfold Spec.nttInv
  rfl

end qum.ntt
