import QumProofs.Spec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# NTT⁻¹ ∘ NTT = id (FIPS 203 Algorithms 9 and 10)

Purely about the specification: no Rust code is involved.

Proof idea: each layer of `ntt` (Cooley-Tukey, length `L`) has a pointwise
closed form; so does each layer of `nttInv` (Gentleman-Sande). For the same `L`,
the inverse layer undoes the forward layer up to a factor 2, because the two
zetas used on each block multiply to −1. Peeling the 7 layers from the inside
out gives 2⁷ · f = 128 · f, and the final scaling by 3303 = 128⁻¹ restores f.
-/

namespace Spec

/-! ## Reading after `List.set` -/

theorem getElem!_set (l : Poly) (i n : Nat) (x : Zq) :
    (l.set i x)[n]! = if n = i ∧ i < l.length then x else l[n]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = n
  · subst h
    by_cases hi : i < l.length
    · simp [hi]
    · simp [hi, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · simp [h, Ne.symm h]

/-! ## One Cooley-Tukey block (Algorithm 9, lines 7–11) -/

/-- After processing `j = start, …, start + k - 1`, the first `k` entries of
    each half of the block are transformed and everything else is untouched. -/
theorem ctBlock_partial (z : Zq) (L start k : Nat) (f : Poly) (hf : f.length = 256)
    (hk : k ≤ L) (hs : start + 2 * L ≤ 256) (n : Nat) :
    ((List.range' start k).foldl (ctStep z L) f).length = 256 ∧
    ((List.range' start k).foldl (ctStep z L) f)[n]! =
      if start ≤ n ∧ n < start + k then f[n]! + z * f[n + L]!
      else if start + L ≤ n ∧ n < start + L + k then f[n - L]! - z * f[n]!
      else f[n]! := by
  induction k generalizing n with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil]
    exact ⟨hf, by rw [if_neg (by omega), if_neg (by omega)]⟩
  | succ k ih =>
    have hlen := (ih (by omega) 0).1
    have hj := (ih (by omega) (start + k)).2
    have hjL := (ih (by omega) (start + k + L)).2
    have hn := (ih (by omega) n).2
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    generalize (List.range' start k).foldl (ctStep z L) f = g at hlen hj hjL hn ⊢
    rw [if_neg (by omega), if_neg (by omega)] at hj hjL
    unfold ctStep
    dsimp only
    refine ⟨by simp [hlen], ?_⟩
    rw [getElem!_set, getElem!_set]
    simp only [hj, hjL, hn, List.length_set, hlen]
    by_cases e1 : n = start + k
    · subst e1; split_ifs <;> first | omega | rfl
    · by_cases e2 : n = start + k + L
      · subst e2
        rw [show start + k + L - L = start + k by omega]
        split_ifs <;> first | omega | rfl
      · split_ifs <;> first | omega | rfl

/-! ## One Gentleman-Sande block (Algorithm 10, lines 7–11) -/

theorem gsBlock_partial (z : Zq) (L start k : Nat) (f : Poly) (hf : f.length = 256)
    (hk : k ≤ L) (hs : start + 2 * L ≤ 256) (n : Nat) :
    ((List.range' start k).foldl (gsStep z L) f).length = 256 ∧
    ((List.range' start k).foldl (gsStep z L) f)[n]! =
      if start ≤ n ∧ n < start + k then f[n]! + f[n + L]!
      else if start + L ≤ n ∧ n < start + L + k then z * (f[n]! - f[n - L]!)
      else f[n]! := by
  induction k generalizing n with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil]
    exact ⟨hf, by rw [if_neg (by omega), if_neg (by omega)]⟩
  | succ k ih =>
    have hlen := (ih (by omega) 0).1
    have hj := (ih (by omega) (start + k)).2
    have hjL := (ih (by omega) (start + k + L)).2
    have hn := (ih (by omega) n).2
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    generalize (List.range' start k).foldl (gsStep z L) f = g at hlen hj hjL hn ⊢
    rw [if_neg (by omega), if_neg (by omega)] at hj hjL
    unfold gsStep
    dsimp only
    refine ⟨by simp [hlen], ?_⟩
    rw [getElem!_set, getElem!_set]
    simp only [hj, hjL, hn, List.length_set, hlen]
    by_cases e1 : n = start + k
    · subst e1; split_ifs <;> first | omega | rfl
    · by_cases e2 : n = start + k + L
      · subst e2
        rw [show start + k + L - L = start + k by omega]
        split_ifs <;> first | omega | rfl
      · split_ifs <;> first | omega | rfl

theorem ctBlockFull (z : Zq) (L start : Nat) (f : Poly) (hf : f.length = 256)
    (hs : start + 2 * L ≤ 256) (n : Nat) :
    (ctBlock z L start f).length = 256 ∧
    (ctBlock z L start f)[n]! =
      if start ≤ n ∧ n < start + L then f[n]! + z * f[n + L]!
      else if start + L ≤ n ∧ n < start + L + L then f[n - L]! - z * f[n]!
      else f[n]! :=
  ctBlock_partial z L start L f hf le_rfl hs n

theorem gsBlockFull (z : Zq) (L start : Nat) (f : Poly) (hf : f.length = 256)
    (hs : start + 2 * L ≤ 256) (n : Nat) :
    (gsBlock z L start f).length = 256 ∧
    (gsBlock z L start f)[n]! =
      if start ≤ n ∧ n < start + L then f[n]! + f[n + L]!
      else if start + L ≤ n ∧ n < start + L + L then z * (f[n]! - f[n - L]!)
      else f[n]! :=
  gsBlock_partial z L start L f hf le_rfl hs n

/-! ## Block arithmetic -/

theorem blk_div_mod (L b r : Nat) (hr : r < 2 * L) :
    (2 * L * b + r) / (2 * L) = b ∧ (2 * L * b + r) % (2 * L) = r := by
  have hL : 0 < 2 * L := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hr]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Every index decomposes as block number and offset. -/
theorem blk_decomp (L n : Nat) : n = 2 * L * (n / (2 * L)) + n % (2 * L) :=
  (Nat.div_add_mod n (2 * L)).symm

/-! ## One NTT layer (Algorithm 9, lines 4–12) in closed form -/

/-- Entry `n` after the NTT layer with block half-length `L`, first zeta index `i0`. -/
def ctPt (L i0 : Nat) (f : Poly) (n : Nat) : Zq :=
  if n % (2 * L) < L then f[n]! + zeta (i0 + n / (2 * L)) * f[n + L]!
  else f[n - L]! - zeta (i0 + n / (2 * L)) * f[n]!

theorem nttLayer_partial (L i0 k : Nat) (f : Poly) (hf : f.length = 256) (hL : 0 < L)
    (hk : 2 * L * k ≤ 256) (n : Nat) :
    ((List.range k).foldl (nttBlock L) (f, i0)).1.length = 256 ∧
    ((List.range k).foldl (nttBlock L) (f, i0)).2 = i0 + k ∧
    ((List.range k).foldl (nttBlock L) (f, i0)).1[n]! =
      if n < 2 * L * k then ctPt L i0 f n else f[n]! := by
  induction k generalizing n with
  | zero => simp [hf]
  | succ k ih =>
    have hk' : 2 * L * k + 2 * L ≤ 256 := by rw [Nat.mul_succ] at hk; exact hk
    have ih' := fun m => ih (by omega) m
    obtain ⟨hlen, hi, -⟩ := ih' 0
    have hst := fun m => (ih' m).2.2
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (nttBlock L) (f, i0) = st at hlen hi hst ⊢
    obtain ⟨g, j⟩ := st
    simp only at hlen hi hst
    subst hi
    unfold nttBlock
    simp only
    have hb := fun m => ctBlockFull (zeta (i0 + k)) L (2 * L * k) g hlen hk' m
    refine ⟨(hb 0).1, rfl, ?_⟩
    rw [(hb n).2, Nat.mul_succ]
    generalize hP : 2 * L * k = P at hst hk' ⊢
    by_cases h2 : P ≤ n ∧ n < P + 2 * L
    · obtain ⟨r, rfl⟩ : ∃ r, n = P + r := ⟨n - P, by omega⟩
      have hr : r < 2 * L := by omega
      obtain ⟨hdiv, hmod⟩ := blk_div_mod L k r hr
      rw [hP] at hdiv hmod
      unfold ctPt
      rw [hdiv, hmod]
      simp only [hst]
      split_ifs <;> first | omega | rfl
    · rw [hst]
      split_ifs <;> first | omega | rfl

/-! ## One NTT⁻¹ layer (Algorithm 10, lines 4–12) in closed form -/

/-- Entry `n` after the NTT⁻¹ layer with block half-length `L`, first zeta index `i0`
    (decreasing by one per block). -/
def gsPt (L i0 : Nat) (f : Poly) (n : Nat) : Zq :=
  if n % (2 * L) < L then f[n]! + f[n + L]!
  else zeta (i0 - n / (2 * L)) * (f[n]! - f[n - L]!)

theorem invLayer_partial (L i0 k : Nat) (f : Poly) (hf : f.length = 256) (hL : 0 < L)
    (hk : 2 * L * k ≤ 256) (n : Nat) :
    ((List.range k).foldl (invBlock L) (f, i0)).1.length = 256 ∧
    ((List.range k).foldl (invBlock L) (f, i0)).2 = i0 - k ∧
    ((List.range k).foldl (invBlock L) (f, i0)).1[n]! =
      if n < 2 * L * k then gsPt L i0 f n else f[n]! := by
  induction k generalizing n with
  | zero => simp [hf]
  | succ k ih =>
    have hk' : 2 * L * k + 2 * L ≤ 256 := by rw [Nat.mul_succ] at hk; exact hk
    have ih' := fun m => ih (by omega) m
    obtain ⟨hlen, hi, -⟩ := ih' 0
    have hst := fun m => (ih' m).2.2
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (invBlock L) (f, i0) = st at hlen hi hst ⊢
    obtain ⟨g, j⟩ := st
    simp only at hlen hi hst
    subst hi
    unfold invBlock
    simp only
    have hb := fun m => gsBlockFull (zeta (i0 - k)) L (2 * L * k) g hlen hk' m
    refine ⟨(hb 0).1, by omega, ?_⟩
    rw [(hb n).2, Nat.mul_succ]
    generalize hP : 2 * L * k = P at hst hk' ⊢
    by_cases h2 : P ≤ n ∧ n < P + 2 * L
    · obtain ⟨r, rfl⟩ : ∃ r, n = P + r := ⟨n - P, by omega⟩
      have hr : r < 2 * L := by omega
      obtain ⟨hdiv, hmod⟩ := blk_div_mod L k r hr
      rw [hP] at hdiv hmod
      unfold gsPt
      rw [hdiv, hmod]
      simp only [hst]
      split_ifs <;> first | omega | rfl
    · rw [hst]
      split_ifs <;> first | omega | rfl

/-! ## Whole layers -/

theorem nttLayer_full (L i0 m : Nat) (f : Poly) (hf : f.length = 256) (hL : 0 < L)
    (hm : L * m = 128) :
    (nttLayer L (f, i0)).1.length = 256 ∧ (nttLayer L (f, i0)).2 = i0 + m ∧
    ∀ n < 256, (nttLayer L (f, i0)).1[n]! = ctPt L i0 f n := by
  have hdiv : 128 / L = m := Nat.div_eq_of_eq_mul_left hL (by rw [Nat.mul_comm, hm])
  have h256 : 2 * L * m = 256 := by rw [Nat.mul_assoc, hm]
  unfold nttLayer
  rw [hdiv]
  refine ⟨(nttLayer_partial L i0 m f hf hL (by omega) 0).1,
    (nttLayer_partial L i0 m f hf hL (by omega) 0).2.1, fun n hn => ?_⟩
  rw [(nttLayer_partial L i0 m f hf hL (by omega) n).2.2, if_pos (by omega)]

theorem invLayer_full (L i0 m : Nat) (f : Poly) (hf : f.length = 256) (hL : 0 < L)
    (hm : L * m = 128) :
    (invLayer L (f, i0)).1.length = 256 ∧ (invLayer L (f, i0)).2 = i0 - m ∧
    ∀ n < 256, (invLayer L (f, i0)).1[n]! = gsPt L i0 f n := by
  have hdiv : 128 / L = m := Nat.div_eq_of_eq_mul_left hL (by rw [Nat.mul_comm, hm])
  have h256 : 2 * L * m = 256 := by rw [Nat.mul_assoc, hm]
  unfold invLayer
  rw [hdiv]
  refine ⟨(invLayer_partial L i0 m f hf hL (by omega) 0).1,
    (invLayer_partial L i0 m f hf hL (by omega) 0).2.1, fun n hn => ?_⟩
  rw [(invLayer_partial L i0 m f hf hL (by omega) n).2.2, if_pos (by omega)]

/-! ## Lists of length 256 -/

theorem ext256 {a b : Poly} (ha : a.length = 256) (hb : b.length = 256)
    (h : ∀ n < 256, a[n]! = b[n]!) : a = b := by
  apply List.ext_getElem (by rw [ha, hb])
  intro n h1 h2
  have := h n (by omega)
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] using this

theorem getElem!_map_mul (f : Poly) (c : Zq) (n : Nat) : (f.map (c * ·))[n]! = c * f[n]! := by
  by_cases hn : n < f.length
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hn, hn]
  · have h1 : f[n]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hn)
    simp [List.getElem!_eq_getElem?_getD, h1]
    rfl

/-! ## The inverse layer undoes the forward layer, up to a factor 2 -/

theorem inv_ct_layer (L m iC iG : Nat) (f : Poly) (hf : f.length = 256) (hL : 0 < L)
    (hm : L * m = 128) (hz : ∀ b < m, zeta (iG - b) * zeta (iC + b) = -1) :
    (invLayer L ((nttLayer L (f, iC)).1, iG)).1 = f.map (2 * ·) := by
  obtain ⟨hgl, -, hg⟩ := nttLayer_full L iC m f hf hL hm
  obtain ⟨hil, -, hi⟩ := invLayer_full L iG m _ hgl hL hm
  have h256 : 2 * L * m = 256 := by rw [Nat.mul_assoc, hm]
  apply ext256 hil (by simp [hf])
  intro n hn
  rw [hi n hn, getElem!_map_mul]
  -- n = 2·L·b + r with b < m, r < 2L
  have hdec := blk_decomp L n
  generalize n / (2 * L) = b at hdec
  generalize hr : n % (2 * L) = r at hdec
  have hr2 : r < 2 * L := hr ▸ Nat.mod_lt _ (by omega)
  have hbm : b < m := by
    have : 2 * L * b < 2 * L * m := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  subst hdec
  have hb1 : 2 * L * b + 2 * L ≤ 256 := by
    have := Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt hbm)
    rw [Nat.mul_succ, h256] at this; exact this
  obtain ⟨hd0, hm0⟩ := blk_div_mod L b r hr2
  unfold gsPt
  rw [hd0, hm0]
  by_cases hrL : r < L
  · -- first half: (f + ζ f') + (f − ζ f') = 2f
    obtain ⟨hd1, hm1⟩ := blk_div_mod L b (r + L) (by omega)
    rw [if_pos hrL]
    generalize hP : 2 * L * b = P at *
    rw [hg _ hn, hg _ (by omega)]
    unfold ctPt
    rw [hd0, hm0, show P + r + L = P + (r + L) by omega, hd1, hm1,
      if_pos hrL, if_neg (by omega), show P + (r + L) - L = P + r by omega]
    ring
  · -- second half: ζ' ((f − ζ f') − (f + ζ f')) = −2 ζ' ζ f' = 2 f'
    obtain ⟨hd1, hm1⟩ := blk_div_mod L b (r - L) (by omega)
    rw [if_neg hrL]
    have hzb := hz b hbm
    generalize hP : 2 * L * b = P at *
    rw [hg _ hn, hg _ (by omega)]
    unfold ctPt
    rw [hd0, hm0, show P + r - L = P + (r - L) by omega, hd1, hm1,
      if_neg hrL, if_pos (by omega), show P + (r - L) + L = P + r by omega]
    linear_combination (-2 * f[P + r]!) * hzb

/-- Inverse layers commute with scaling. -/
theorem invLayer_smul (L m i : Nat) (f : Poly) (hf : f.length = 256) (hL : 0 < L)
    (hm : L * m = 128) (c : Zq) :
    (invLayer L (f.map (c * ·), i)).1 = (invLayer L (f, i)).1.map (c * ·) := by
  obtain ⟨hl1, -, h1⟩ := invLayer_full L i m (f.map (c * ·)) (by simp [hf]) hL hm
  obtain ⟨hl2, -, h2⟩ := invLayer_full L i m f hf hL hm
  apply ext256 hl1 (by simp [hl2])
  intro n hn
  rw [h1 n hn, getElem!_map_mul, h2 n hn]
  unfold gsPt
  simp only [getElem!_map_mul]
  split_ifs <;> ring

/-! ## Peeling the layers -/

/-- The inverse layer, applied to a scaled forward layer, cancels it and doubles
    the scale factor. -/
theorem peel (L m iC iG j : Nat) (h : Poly) (hh : h.length = 256) (hL : 0 < L)
    (hm : L * m = 128) (hz : ∀ b < m, zeta (iG - b) * zeta (iC + b) = -1) (hj : iG - m = j)
    (c : Zq) :
    invLayer L ((nttLayer L (h, iC)).1.map (c * ·), iG) = (h.map ((2 * c) * ·), j) := by
  have hgl := (nttLayer_full L iC m h hh hL hm).1
  apply Prod.ext
  · rw [invLayer_smul L m iG _ hgl hL hm c, inv_ct_layer L m iC iG h hh hL hm hz, List.map_map]
    congr 1
    funext x
    simp only [Function.comp]
    ring
  · rw [← hj]
    exact (invLayer_full L iG m _ (by simp [hgl]) hL hm).2.1

/-- `peel` for the innermost layer, whose input is not scaled yet. -/
theorem peel1 (L m iC iG j : Nat) (h : Poly) (hh : h.length = 256) (hL : 0 < L)
    (hm : L * m = 128) (hz : ∀ b < m, zeta (iG - b) * zeta (iC + b) = -1) (hj : iG - m = j) :
    invLayer L ((nttLayer L (h, iC)).1, iG) = (h.map ((2 * 1) * ·), j) := by
  have e : (nttLayer L (h, iC)).1 = (nttLayer L (h, iC)).1.map ((1 : Zq) * ·) := by simp
  rw [e]
  exact peel L m iC iG j h hh hL hm hz hj 1

/-- Forward layer, with its output zeta index made explicit. -/
theorem fwd (L m i j : Nat) (g : Poly) (hg : g.length = 256) (hL : 0 < L) (hm : L * m = 128)
    (hj : i + m = j) : nttLayer L (g, i) = ((nttLayer L (g, i)).1, j) :=
  Prod.ext rfl ((nttLayer_full L i m g hg hL hm).2.1.trans hj)

/-- For each layer, the zetas used by NTT⁻¹ and by NTT on the same block
    multiply to −1 (checked by kernel computation over all 127 blocks). -/
theorem zeta_pairs :
    (∀ b < 64, zeta (127 - b) * zeta (64 + b) = -1) ∧
    (∀ b < 32, zeta (63 - b) * zeta (32 + b) = -1) ∧
    (∀ b < 16, zeta (31 - b) * zeta (16 + b) = -1) ∧
    (∀ b < 8, zeta (15 - b) * zeta (8 + b) = -1) ∧
    (∀ b < 4, zeta (7 - b) * zeta (4 + b) = -1) ∧
    (∀ b < 2, zeta (3 - b) * zeta (2 + b) = -1) ∧
    (∀ b < 1, zeta (1 - b) * zeta (1 + b) = -1) := by
  decide +kernel

/-- 3303 = 128⁻¹ mod q. -/
theorem inv128 : (128 : Zq) * 3303 = 1 := by decide

/-- **Main theorem.** FIPS 203 Algorithm 10 inverts Algorithm 9:
    NTT⁻¹(NTT(f)) = f for every polynomial f ∈ R_q. -/
theorem nttInv_ntt (f : Poly) (hf : f.length = 256) : nttInv (ntt f) = f := by
  obtain ⟨z2, z4, z8, z16, z32, z64, z128⟩ := zeta_pairs
  have L128 := (nttLayer_full 128 1 1 f hf (by norm_num) (by norm_num)).1
  have L64 := (nttLayer_full 64 2 2 _ L128 (by norm_num) (by norm_num)).1
  have L32 := (nttLayer_full 32 4 4 _ L64 (by norm_num) (by norm_num)).1
  have L16 := (nttLayer_full 16 8 8 _ L32 (by norm_num) (by norm_num)).1
  have L8 := (nttLayer_full 8 16 16 _ L16 (by norm_num) (by norm_num)).1
  have L4 := (nttLayer_full 4 32 32 _ L8 (by norm_num) (by norm_num)).1
  unfold nttInv ntt
  simp only [nttLens, invLens, List.foldl]
  rw [fwd 128 1 1 2 f hf (by norm_num) (by norm_num) (by norm_num),
    fwd 64 2 2 4 _ L128 (by norm_num) (by norm_num) (by norm_num),
    fwd 32 4 4 8 _ L64 (by norm_num) (by norm_num) (by norm_num),
    fwd 16 8 8 16 _ L32 (by norm_num) (by norm_num) (by norm_num),
    fwd 8 16 16 32 _ L16 (by norm_num) (by norm_num) (by norm_num),
    fwd 4 32 32 64 _ L8 (by norm_num) (by norm_num) (by norm_num),
    fwd 2 64 64 128 _ L4 (by norm_num) (by norm_num) (by norm_num)]
  rw [peel1 2 64 64 127 63 _ L4 (by norm_num) (by norm_num) z2 (by norm_num),
    peel 4 32 32 63 31 _ L8 (by norm_num) (by norm_num) z4 (by norm_num),
    peel 8 16 16 31 15 _ L16 (by norm_num) (by norm_num) z8 (by norm_num),
    peel 16 8 8 15 7 _ L32 (by norm_num) (by norm_num) z16 (by norm_num),
    peel 32 4 4 7 3 _ L64 (by norm_num) (by norm_num) z32 (by norm_num),
    peel 64 2 2 3 1 _ L128 (by norm_num) (by norm_num) z64 (by norm_num),
    peel 128 1 1 1 0 _ hf (by norm_num) (by norm_num) z128 (by norm_num)]
  rw [List.map_map]
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, id]
  linear_combination x * inv128

end Spec
