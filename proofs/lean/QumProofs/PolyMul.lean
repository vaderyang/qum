import QumProofs.Inverse
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Intervals

/-!
# NTT turns multiplication in R_q into MultiplyNTTs (FIPS 203 §4.3.1)

R_q = Z_q[X]/(X²⁵⁶ + 1). The NTT maps f ∈ R_q to the 128 residues
f mod (X² − γ_c), γ_c = ζ^(2·BitRev7(c)+1). Since γ_c¹²⁸ = −1, reduction modulo
X² − γ_c is a ring homomorphism from R_q, and multiplication in
Z_q[X]/(X² − γ_c) is BaseCaseMultiply. We realise Z_q[X]/(X² − γ) as Mathlib's
`QuadraticAlgebra Zq γ 0` (elements x + y·ω with ω² = γ).
-/

namespace Spec

open Polynomial

instance : Fact (1 < 3329) := ⟨by norm_num⟩

/-- The polynomial with coefficient list `f` (of length 256). -/
noncomputable def toPolynomial (f : Poly) : Zq[X] :=
  ∑ k ∈ Finset.range 256, C f[k]! * X ^ k

/-- Multiplication in R_q = Z_q[X]/(X²⁵⁶ + 1) (FIPS 203 §2.4.4). -/
noncomputable def polyMul (f g : Poly) : Poly :=
  (List.range 256).map (fun n => ((toPolynomial f * toPolynomial g) %ₘ (X ^ 256 + 1)).coeff n)

/-- Z_q[X]/(X² − γ). -/
abbrev Quad (γ : Zq) := QuadraticAlgebra Zq γ 0

/-- f mod (X² − γ), as an element of Z_q[X]/(X² − γ). -/
noncomputable def ev (γ : Zq) (f : Poly) : Quad γ :=
  aeval (QuadraticAlgebra.omega : Quad γ) (toPolynomial f)

/-! ## Sums over even and odd indices -/

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (a : Nat → M) (N : Nat) :
    ∑ k ∈ Finset.range (2 * N), a k = ∑ v ∈ Finset.range N, (a (2 * v) + a (2 * v + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-! ## Components of `ev` -/

theorem omega_sq (γ : Zq) : (QuadraticAlgebra.omega : Quad γ) ^ 2 = algebraMap Zq (Quad γ) γ := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem omega_pow_even (γ : Zq) (v : Nat) :
    (QuadraticAlgebra.omega : Quad γ) ^ (2 * v) = algebraMap Zq (Quad γ) (γ ^ v) := by
  rw [pow_mul, omega_sq, map_pow]

theorem re_sum' {γ : Zq} {ι : Type*} (s : Finset ι) (z : ι → Quad γ) :
    (∑ i ∈ s, z i).re = ∑ i ∈ s, (z i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticAlgebra.re_add, ih]

theorem im_sum' {γ : Zq} {ι : Type*} (s : Finset ι) (z : ι → Quad γ) :
    (∑ i ∈ s, z i).im = ∑ i ∈ s, (z i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticAlgebra.im_add, ih]

theorem term_re_im (γ x y : Zq) :
    (algebraMap Zq (Quad γ) x + algebraMap Zq (Quad γ) y * QuadraticAlgebra.omega).re = x ∧
    (algebraMap Zq (Quad γ) x + algebraMap Zq (Quad γ) y * QuadraticAlgebra.omega).im = y := by
  rw [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.algebraMap_eq]
  constructor
  · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_C,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega]
    ring
  · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_C,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega]
    ring

/-- `ev` has components (Σ f[2v] γ^v, Σ f[2v+1] γ^v): it is f mod (X² − γ). -/
theorem ev_re_im (γ : Zq) (f : Poly) :
    (ev γ f).re = ∑ v ∈ Finset.range 128, f[2 * v]! * γ ^ v ∧
    (ev γ f).im = ∑ v ∈ Finset.range 128, f[2 * v + 1]! * γ ^ v := by
  have h : ev γ f = ∑ v ∈ Finset.range 128,
      (algebraMap Zq (Quad γ) (f[2 * v]! * γ ^ v) +
        algebraMap Zq (Quad γ) (f[2 * v + 1]! * γ ^ v) * QuadraticAlgebra.omega) := by
    unfold ev toPolynomial
    rw [map_sum, show (256 : Nat) = 2 * 128 by norm_num, sum_range_two_mul]
    apply Finset.sum_congr rfl
    intro v _
    simp only [map_mul, aeval_C, aeval_X_pow, aeval_X, pow_succ, omega_pow_even, map_mul]
    ring
  rw [h, re_sum', im_sum']
  exact ⟨Finset.sum_congr rfl fun v _ => (term_re_im γ _ _).1,
    Finset.sum_congr rfl fun v _ => (term_re_im γ _ _).2⟩

/-! ## Reduction modulo X² − γ is multiplicative on R_q when γ¹²⁸ = −1 -/

theorem monic_X256 : (X ^ 256 + 1 : Zq[X]).Monic :=
  monic_X_pow_add (by rw [degree_one]; exact WithBot.coe_lt_coe.mpr (by norm_num))

theorem natDegree_X256 : (X ^ 256 + 1 : Zq[X]).natDegree = 256 := by
  rw [← C_1, natDegree_X_pow_add_C]

/-- `polyMul f g` lists the coefficients of (f·g) mod (X²⁵⁶ + 1). -/
theorem toPolynomial_polyMul (f g : Poly) :
    toPolynomial (polyMul f g) = (toPolynomial f * toPolynomial g) %ₘ (X ^ 256 + 1) := by
  have hdeg : ((toPolynomial f * toPolynomial g) %ₘ (X ^ 256 + 1)).natDegree < 256 := by
    have := natDegree_modByMonic_lt (toPolynomial f * toPolynomial g) monic_X256
      (by intro h; have := congrArg natDegree h; rw [natDegree_X256] at this; simp at this)
    rwa [natDegree_X256] at this
  set p := (toPolynomial f * toPolynomial g) %ₘ (X ^ 256 + 1) with hp
  conv_rhs => rw [as_sum_range' p 256 hdeg]
  rw [toPolynomial]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← C_mul_X_pow_eq_monomial]
  congr 2
  simp [polyMul, hk, hp]

theorem aeval_X256 (γ : Zq) (hγ : γ ^ 128 = -1) :
    aeval (QuadraticAlgebra.omega : Quad γ) (X ^ 256 + 1 : Zq[X]) = 0 := by
  rw [map_add, map_one, aeval_X_pow, show 256 = 2 * 128 by norm_num, omega_pow_even, hγ]
  simp

/-- **Multiplicativity.** f·g mod (X² − γ) = (f mod (X² − γ))·(g mod (X² − γ)). -/
theorem ev_polyMul (γ : Zq) (hγ : γ ^ 128 = -1) (f g : Poly) :
    ev γ (polyMul f g) = ev γ f * ev γ g := by
  unfold ev
  rw [toPolynomial_polyMul, ← map_mul]
  set p := toPolynomial f * toPolynomial g
  conv_rhs => rw [← modByMonic_add_div p (X ^ 256 + 1)]
  rw [map_add, map_mul, aeval_X256 γ hγ, zero_mul, add_zero]

/-! ## Closed form of the NTT: layer by layer -/

/-- After the layers down to block size `S` (`nb` blocks), block `c` holds
    f mod (X^S − W c): its entry `t` is Σ_u f[S·u + t] · (W c)^u. -/
def LevelInv (f : Poly) (S nb : Nat) (W : Nat → Zq) (g : Poly) : Prop :=
  g.length = 256 ∧
    ∀ c < nb, ∀ t < S, g[S * c + t]! = ∑ u ∈ Finset.range nb, f[S * u + t]! * W c ^ u

/-- The moduli after splitting X^{2L} − W c into (X^L − z)(X^L + z), z = zeta(i0 + c). -/
def splitW (i0 : Nat) (c' : Nat) : Zq :=
  if c' % 2 = 0 then zeta (i0 + c' / 2) else -zeta (i0 + c' / 2)

/-- One Cooley-Tukey layer splits every block: if zeta(i0 + c)² = W c, the
    invariant goes from block size 2L to L. -/
theorem level_step (f g : Poly) (L m i0 : Nat) (W : Nat → Zq) (hL : 0 < L) (hm : L * m = 128)
    (hinv : LevelInv f (2 * L) m W g) (hz : ∀ c < m, zeta (i0 + c) ^ 2 = W c) :
    LevelInv f L (2 * m) (splitW i0) (nttLayer L (g, i0)).1 := by
  obtain ⟨hg, hgv⟩ := hinv
  obtain ⟨hl, -, hv⟩ := nttLayer_full L i0 m g hg hL hm
  refine ⟨hl, fun c' hc' t ht => ?_⟩
  have h256 : 2 * L * m = 256 := by rw [Nat.mul_assoc, hm]
  obtain ⟨c, e, he, rfl⟩ : ∃ c e, e < 2 ∧ c' = 2 * c + e :=
    ⟨c' / 2, c' % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod c' 2).symm⟩
  have hcm : c < m := by omega
  have hcm1 : 2 * L * c + 2 * L ≤ 256 := by
    have := Nat.mul_le_mul_left (2 * L) (Nat.succ_le_of_lt hcm)
    rw [Nat.mul_succ, h256] at this; exact this
  have hz' := hz c hcm
  -- split the target sum over u < 2m into even and odd u
  rw [sum_range_two_mul]
  have hidx : ∀ v, L * (2 * v) + t = 2 * L * v + t ∧ L * (2 * v + 1) + t = 2 * L * v + (t + L) :=
    fun v => ⟨by ring, by ring⟩
  simp only [(hidx _).1, (hidx _).2]
  have hsplit : ∀ w : Zq, w ^ 2 = W c → ∀ v, w ^ (2 * v) = W c ^ v ∧ w ^ (2 * v + 1) = w * W c ^ v :=
    fun w hw v => ⟨by rw [pow_mul, hw], by rw [pow_succ, pow_mul, hw]; ring⟩
  interval_cases e
  · -- first half of the parent block: modulus X^L − z
    have hW : splitW i0 (2 * c + 0) = zeta (i0 + c) := by simp [splitW]
    rw [hW]
    obtain ⟨hd, hmd⟩ := blk_div_mod L c t (by omega)
    rw [show L * (2 * c + 0) + t = 2 * L * c + t by ring, hv _ (by omega)]
    unfold ctPt
    rw [hd, hmd, if_pos ht, hgv c hcm t (by omega),
      show 2 * L * c + t + L = 2 * L * c + (t + L) by ring, hgv c hcm (t + L) (by omega),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [(hsplit _ hz' v).1, (hsplit _ hz' v).2]
    ring
  · -- second half: modulus X^L + z
    have hW : splitW i0 (2 * c + 1) = -zeta (i0 + c) := by
      unfold splitW
      rw [if_neg (by omega), show (2 * c + 1) / 2 = c by omega]
    rw [hW]
    have hz'' : (-zeta (i0 + c)) ^ 2 = W c := by rw [neg_sq]; exact hz'
    obtain ⟨hd, hmd⟩ := blk_div_mod L c (L + t) (by omega)
    rw [show L * (2 * c + 1) + t = 2 * L * c + (L + t) by ring, hv _ (by omega)]
    unfold ctPt
    rw [hd, hmd, if_neg (by omega), show 2 * L * c + (L + t) - L = 2 * L * c + t by omega,
      hgv c hcm t (by omega), show 2 * L * c + (L + t) = 2 * L * c + (t + L) by ring,
      hgv c hcm (t + L) (by omega), Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [(hsplit _ hz'' v).1, (hsplit _ hz'' v).2]
    ring

/-- Each layer's zetas square to the moduli of the previous layer, and the final
    moduli are the γ_c of Algorithm 11 (checked by kernel computation). -/
theorem split_facts :
    (∀ c < 1, zeta (1 + c) ^ 2 = -1) ∧
    (∀ c < 2, zeta (2 + c) ^ 2 = splitW 1 c) ∧
    (∀ c < 4, zeta (4 + c) ^ 2 = splitW 2 c) ∧
    (∀ c < 8, zeta (8 + c) ^ 2 = splitW 4 c) ∧
    (∀ c < 16, zeta (16 + c) ^ 2 = splitW 8 c) ∧
    (∀ c < 32, zeta (32 + c) ^ 2 = splitW 16 c) ∧
    (∀ c < 64, zeta (64 + c) ^ 2 = splitW 32 c) ∧
    (∀ c < 128, splitW 64 c = gamma c) := by
  decide +kernel

/-- `ntt` is the composition of its 7 layers, with the zeta indices made explicit. -/
theorem ntt_eq_layers (f : Poly) (hf : f.length = 256) :
    ntt f = (nttLayer 2 ((nttLayer 4 ((nttLayer 8 ((nttLayer 16 ((nttLayer 32
      ((nttLayer 64 ((nttLayer 128 (f, 1)).1, 2)).1, 4)).1, 8)).1, 16)).1, 32)).1, 64)).1 := by
  have L128 := (nttLayer_full 128 1 1 f hf (by norm_num) (by norm_num)).1
  have L64 := (nttLayer_full 64 2 2 _ L128 (by norm_num) (by norm_num)).1
  have L32 := (nttLayer_full 32 4 4 _ L64 (by norm_num) (by norm_num)).1
  have L16 := (nttLayer_full 16 8 8 _ L32 (by norm_num) (by norm_num)).1
  have L8 := (nttLayer_full 8 16 16 _ L16 (by norm_num) (by norm_num)).1
  have L4 := (nttLayer_full 4 32 32 _ L8 (by norm_num) (by norm_num)).1
  unfold ntt
  simp only [nttLens, List.foldl]
  rw [fwd 128 1 1 2 f hf (by norm_num) (by norm_num) (by norm_num),
    fwd 64 2 2 4 _ L128 (by norm_num) (by norm_num) (by norm_num),
    fwd 32 4 4 8 _ L64 (by norm_num) (by norm_num) (by norm_num),
    fwd 16 8 8 16 _ L32 (by norm_num) (by norm_num) (by norm_num),
    fwd 8 16 16 32 _ L16 (by norm_num) (by norm_num) (by norm_num),
    fwd 4 32 32 64 _ L8 (by norm_num) (by norm_num) (by norm_num)]

theorem ntt_length (f : Poly) (hf : f.length = 256) : (ntt f).length = 256 := by
  rw [ntt_eq_layers f hf]
  have L128 := (nttLayer_full 128 1 1 f hf (by norm_num) (by norm_num)).1
  have L64 := (nttLayer_full 64 2 2 _ L128 (by norm_num) (by norm_num)).1
  have L32 := (nttLayer_full 32 4 4 _ L64 (by norm_num) (by norm_num)).1
  have L16 := (nttLayer_full 16 8 8 _ L32 (by norm_num) (by norm_num)).1
  have L8 := (nttLayer_full 8 16 16 _ L16 (by norm_num) (by norm_num)).1
  have L4 := (nttLayer_full 4 32 32 _ L8 (by norm_num) (by norm_num)).1
  exact (nttLayer_full 2 64 64 _ L4 (by norm_num) (by norm_num)).1

/-- **Closed form of the NTT** (FIPS 203 §4.3): entries 2c and 2c+1 of NTT(f)
    are the coefficients of f mod (X² − γ_c). -/
theorem ntt_closed (f : Poly) (hf : f.length = 256) (c : Nat) (hc : c < 128) :
    (ntt f)[2 * c]! = (ev (gamma c) f).re ∧ (ntt f)[2 * c + 1]! = (ev (gamma c) f).im := by
  obtain ⟨z1, z2, z4, z8, z16, z32, z64, zγ⟩ := split_facts
  have I0 : LevelInv f 256 1 (fun _ => -1) f := by
    refine ⟨hf, fun c hc t _ => ?_⟩
    obtain rfl : c = 0 := by omega
    simp
  have I1 := level_step f _ 128 1 1 _ (by norm_num) (by norm_num) I0 z1
  have I2 := level_step f _ 64 2 2 _ (by norm_num) (by norm_num) I1 z2
  have I3 := level_step f _ 32 4 4 _ (by norm_num) (by norm_num) I2 z4
  have I4 := level_step f _ 16 8 8 _ (by norm_num) (by norm_num) I3 z8
  have I5 := level_step f _ 8 16 16 _ (by norm_num) (by norm_num) I4 z16
  have I6 := level_step f _ 4 32 32 _ (by norm_num) (by norm_num) I5 z32
  have I7 := level_step f _ 2 64 64 _ (by norm_num) (by norm_num) I6 z64
  have hntt := ntt_eq_layers f hf
  rw [hntt]
  obtain ⟨hre, him⟩ := ev_re_im (gamma c) f
  have e0 := I7.2 c (by norm_num; omega) 0 (by norm_num)
  have e1 := I7.2 c (by norm_num; omega) 1 (by norm_num)
  rw [zγ c hc] at e0 e1
  simp only [Nat.add_zero] at e0
  refine ⟨?_, ?_⟩
  · rw [e0, hre]
  · rw [e1, him]

/-! ## Closed form of MultiplyNTTs (Algorithm 11) -/

/-- BaseCaseMultiply on the i-th pair of coefficients of F and G. -/
def bcm (F G : Poly) (i : Nat) : Zq × Zq :=
  baseCaseMultiply F[2 * i]! F[2 * i + 1]! G[2 * i]! G[2 * i + 1]! (gamma i)

theorem multiplyNTTs_partial (F G : Poly) (k : Nat) (hk : k ≤ 128) (n : Nat) :
    ((List.range k).foldl (multiplyStep F G) (List.replicate 256 0)).length = 256 ∧
    ((List.range k).foldl (multiplyStep F G) (List.replicate 256 0))[n]! =
      if n < 2 * k then (if n % 2 = 0 then (bcm F G (n / 2)).1 else (bcm F G (n / 2)).2)
      else (List.replicate 256 (0 : Zq))[n]! := by
  induction k generalizing n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.length_replicate]
    exact ⟨trivial, by rw [if_neg (by omega)]⟩
  | succ k ih =>
    have hlen := (ih (by omega) 0).1
    have hn := (ih (by omega) n).2
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (multiplyStep F G) (List.replicate 256 0) = h at hlen hn ⊢
    unfold multiplyStep
    dsimp only
    refine ⟨by simp [hlen], ?_⟩
    rw [getElem!_set, getElem!_set, hn]
    simp only [List.length_set, hlen]
    unfold bcm
    by_cases e1 : n = 2 * k + 1
    · subst e1
      rw [if_pos ⟨rfl, by omega⟩, if_pos (by omega), if_neg (by omega),
        show (2 * k + 1) / 2 = k by omega]
    · by_cases e2 : n = 2 * k
      · subst e2
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, if_pos (by omega), if_pos (by omega),
          show 2 * k / 2 = k by omega]
      · rw [if_neg (by omega), if_neg (by omega)]
        split_ifs <;> first | omega | rfl

theorem multiplyNTTs_closed (F G : Poly) (i : Nat) (hi : i < 128) :
    (multiplyNTTs F G).length = 256 ∧
    (multiplyNTTs F G)[2 * i]! = (bcm F G i).1 ∧ (multiplyNTTs F G)[2 * i + 1]! = (bcm F G i).2 := by
  unfold multiplyNTTs
  refine ⟨(multiplyNTTs_partial F G 128 le_rfl 0).1, ?_, ?_⟩
  · rw [(multiplyNTTs_partial F G 128 le_rfl _).2, if_pos (by omega), if_pos (by omega),
      show 2 * i / 2 = i by omega]
  · rw [(multiplyNTTs_partial F G 128 le_rfl _).2, if_pos (by omega), if_neg (by omega),
      show (2 * i + 1) / 2 = i by omega]

/-! ## Main theorem -/

theorem polyMul_length (f g : Poly) : (polyMul f g).length = 256 := by simp [polyMul]

/-- γ_c¹²⁸ = −1 for every c, so X² − γ_c divides X²⁵⁶ + 1. -/
theorem gamma_pow : ∀ c < 128, gamma c ^ 128 = -1 := by decide +kernel

/-- **Main theorem** (FIPS 203 §4.3.1). The NTT turns multiplication in
    R_q = Z_q[X]/(X²⁵⁶ + 1) into MultiplyNTTs:
    NTT(f · g) = MultiplyNTTs(NTT(f), NTT(g)). -/
theorem ntt_polyMul (f g : Poly) (hf : f.length = 256) (hg : g.length = 256) :
    ntt (polyMul f g) = multiplyNTTs (ntt f) (ntt g) := by
  apply ext256 (ntt_length _ (polyMul_length f g)) (multiplyNTTs_closed _ _ 0 (by norm_num)).1
  intro n hn
  obtain ⟨c, t, ht, rfl⟩ : ∃ c t, t < 2 ∧ n = 2 * c + t :=
    ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 2).symm⟩
  have hc : c < 128 := by omega
  have hmul := ev_polyMul (gamma c) (gamma_pow c hc) f g
  obtain ⟨hp0, hp1⟩ := ntt_closed (polyMul f g) (polyMul_length f g) c hc
  obtain ⟨hf0, hf1⟩ := ntt_closed f hf c hc
  obtain ⟨hg0, hg1⟩ := ntt_closed g hg c hc
  obtain ⟨-, hm0, hm1⟩ := multiplyNTTs_closed (ntt f) (ntt g) c hc
  interval_cases t
  · rw [Nat.add_zero, hp0, hm0, hmul, QuadraticAlgebra.re_mul]
    unfold bcm baseCaseMultiply
    rw [hf0, hf1, hg0, hg1]
    ring
  · rw [hp1, hm1, hmul, QuadraticAlgebra.im_mul]
    unfold bcm baseCaseMultiply
    rw [hf0, hf1, hg0, hg1]
    ring

/-! ## Addition and subtraction are those of polynomials -/

theorem getElem!_zipWith (op : Zq → Zq → Zq) (f g : Poly) (hf : f.length = 256)
    (hg : g.length = 256) (k : Nat) (hk : k < 256) :
    (List.zipWith op f g)[k]! = op f[k]! g[k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (show k < f.length by omega),
    List.getElem?_eq_getElem (show k < g.length by omega)]

theorem toPolynomial_polyAdd (f g : Poly) (hf : f.length = 256) (hg : g.length = 256) :
    toPolynomial (polyAdd f g) = toPolynomial f + toPolynomial g := by
  unfold toPolynomial polyAdd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [getElem!_zipWith _ f g hf hg k (Finset.mem_range.mp hk), C_add, add_mul]

theorem toPolynomial_polySub (f g : Poly) (hf : f.length = 256) (hg : g.length = 256) :
    toPolynomial (polySub f g) = toPolynomial f - toPolynomial g := by
  unfold toPolynomial polySub
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [getElem!_zipWith _ f g hf hg k (Finset.mem_range.mp hk), C_sub, sub_mul]

end Spec
