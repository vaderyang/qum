import QumProofs.CtSelect
import QumProofs.Sampling
import QumProofs.NttInv
import QumProofs.MultiplyNtts
import QumProofs.PolyAddSub
import QumProofs.KemSpec
open Aeneas Aeneas.Std Result

/-!
# K-PKE and ML-KEM (src/kpke.rs) against FIPS 203 Algorithms 13–18

`PrimsOK P` states that the extracted functions in `src/keccak.rs` compute
H, G, J, PRF and SampleNTT. The theorems hold for any such `P`. In
`KeccakPrims.lean`, `exec_primsOK` supplies this contract for the concrete
FIPS functions given liveness of rejection sampling.
-/

namespace Spec.ParameterSet

-- Machine integers for the const arguments of the extracted functions.
def rank (p : ParameterSet) : Usize := Usize.ofNat p.k (by cases p <;> decide)
def du32 (p : ParameterSet) : U32 := U32.ofNat p.du (by cases p <;> decide)
def dv32 (p : ParameterSet) : U32 := U32.ofNat p.dv (by cases p <;> decide)
def dkPkeSize (p : ParameterSet) : Usize := Usize.ofNat p.dkPkeLen (by cases p <;> decide)
def ekSize (p : ParameterSet) : Usize := Usize.ofNat p.ekLen (by cases p <;> decide)
def dkSize (p : ParameterSet) : Usize := Usize.ofNat p.dkLen (by cases p <;> decide)
def uSize (p : ParameterSet) : Usize := Usize.ofNat p.uBytes (by cases p <;> decide)
def ctSize (p : ParameterSet) : Usize := Usize.ofNat p.ctLen (by cases p <;> decide)
def jSize (p : ParameterSet) : Usize := Usize.ofNat (32 + p.ctLen) (by cases p <;> decide)

@[simp, scalar_tac_simps] theorem rank_val (p : ParameterSet) : p.rank.val = p.k := by cases p <;> rfl
@[simp, scalar_tac_simps] theorem du32_val (p : ParameterSet) : p.du32.val = p.du := by cases p <;> rfl
@[simp, scalar_tac_simps] theorem dv32_val (p : ParameterSet) : p.dv32.val = p.dv := by cases p <;> rfl
@[simp, scalar_tac_simps] theorem dkPkeSize_val (p : ParameterSet) : p.dkPkeSize.val = p.dkPkeLen :=
  by cases p <;> rfl
@[simp, scalar_tac_simps] theorem ekSize_val (p : ParameterSet) : p.ekSize.val = p.ekLen :=
  by cases p <;> rfl
@[simp, scalar_tac_simps] theorem dkSize_val (p : ParameterSet) : p.dkSize.val = p.dkLen :=
  by cases p <;> rfl
@[simp, scalar_tac_simps] theorem uSize_val (p : ParameterSet) : p.uSize.val = p.uBytes :=
  by cases p <;> rfl
@[simp, scalar_tac_simps] theorem ctSize_val (p : ParameterSet) : p.ctSize.val = p.ctLen :=
  by cases p <;> rfl
@[simp, scalar_tac_simps] theorem jSize_val (p : ParameterSet) : p.jSize.val = 32 + p.ctLen :=
  by cases p <;> rfl

theorem k_le (p : ParameterSet) : p.k ≤ 4 := by cases p <;> decide
theorem du_bounds (p : ParameterSet) : 10 ≤ p.du ∧ p.du ≤ 11 := by cases p <;> decide
theorem dv_bounds (p : ParameterSet) : 4 ≤ p.dv ∧ p.dv ≤ 5 := by cases p <;> decide

end Spec.ParameterSet

namespace qum

open Spec.ParameterSet (dkPkeLen ekLen dkLen uBytes vBytes c1Len ctLen)

attribute [local scalar_tac_simps] dkPkeLen ekLen dkLen Slice.length Array.val_to_slice

private theorem usize_bound (n : Usize) : n.val ≤ Usize.max := by
  have h := n.hBounds
  rw [Usize.max, Usize.numBits]
  omega

open ntt (toPoly Wf)

/-- The byte values of a Rust byte array. -/
def abytes {n : Usize} (a : Array U8 n) : List Nat := a.val.map (·.val)

/-- The primitive contract used by the parameterized KEM theorems. -/
structure PrimsOK (P : Spec.Prims) : Prop where
  h : ∀ s, keccak.h s ⦃ out => abytes out = P.H (bvals s) ⦄
  g : ∀ s, keccak.g s ⦃ a b => abytes a = (P.G (bvals s)).1 ∧ abytes b = (P.G (bvals s)).2 ⦄
  j : ∀ s, keccak.j s ⦃ out => abytes out = P.J (bvals s) ⦄
  prf : ∀ s b, keccak.prf s b ⦃ out => abytes out = P.PRF (abytes s) b.val ⦄
  sample : ∀ ρ j i, keccak.sample_ntt ρ j i ⦃ a =>
    Wf a ∧ toPoly a = P.SampleNTT (abytes ρ ++ [j.val, i.val]) ⦄

theorem len_arr {α : Type} {n : Usize} (a : Array α n) : a.val.length = n.val := a.property

theorem bvals_to_slice {n : Usize} (a : Array U8 n) : bvals a.to_slice = abytes a := by
  simp [bvals, abytes, Array.to_slice]

/-! ## The helper models always succeed -/

@[step] theorem wipe_bytes_spec (x : Slice U8) : primitives.wipe_bytes x ⦃ _ => True ⦄ := by
  simp [primitives.wipe_bytes]
@[step] theorem wipe32_spec (x : Array U8 32#usize) : primitives.wipe32 x ⦃ _ => True ⦄ := by
  simp [primitives.wipe32]
@[step] theorem wipe_poly_spec (x : Array U16 256#usize) : primitives.wipe_poly x ⦃ _ => True ⦄ := by
  simp [primitives.wipe_poly]
@[step] theorem wipe_polyvec_spec {k : Usize} (x : Array (Array U16 256#usize) k) :
    primitives.wipe_polyvec x ⦃ _ => True ⦄ := by
  simp [primitives.wipe_polyvec]
@[step] theorem declassify_spec (x : Slice U8) : primitives.declassify x ⦃ _ => True ⦄ := by
  simp [primitives.declassify]

theorem eta_val : kpke.ETA.val = 2 := by simp [kpke.ETA]
theorem K_val : kpke.K.val = 3 := by simp [kpke.K]

theorem DU_val : kpke.DU.val = 10 := by simp [kpke.DU]
theorem DV_val : kpke.DV.val = 4 := by simp [kpke.DV]

@[step] theorem DK_PKE_LEN_spec : kpke.DK_PKE_LEN ⦃ x => x.val = 1152 ⦄ := by
  unfold kpke.DK_PKE_LEN; have := K_val; step*
@[step] theorem EK_LEN_spec : kpke.EK_LEN ⦃ x => x.val = 1184 ⦄ := by
  unfold kpke.EK_LEN; have := K_val; step*
@[step] theorem DK_LEN_spec : kpke.DK_LEN ⦃ x => x.val = 2400 ⦄ := by
  unfold kpke.DK_LEN; have := K_val; step*
@[step] theorem C1_LEN_spec : kpke.C1_LEN ⦃ x => x.val = 960 ⦄ := by
  unfold kpke.C1_LEN; have := K_val; have := DU_val; step*

/-! ## Lists -/

theorem setSlice_eq {α : Type} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _)]

theorem setSlice_nil {α : Type} (l : List α) (i : Nat) : l.setSlice! i [] = l := by
  simp [List.setSlice!]

theorem setSlice_cons {α : Type} (l r : List α) (x : α) (i : Nat)
    (h : i + 1 + r.length ≤ l.length) :
    l.setSlice! i (x :: r) = (l.set i x).setSlice! (i + 1) r := by
  rw [setSlice_eq _ _ _ (by simp; omega), setSlice_eq _ _ _ (by simp; omega)]
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_set_self,
    List.take_set_of_le (le_refl _), List.drop_set_of_lt (show i < i + 1 + r.length by omega)]
  simp [Nat.add_assoc, Nat.add_comm 1]

/-! ## `copy_bytes` and `bytes_eq` -/

theorem copy_bytes_loop_spec (dst : Slice U8) (off : Usize) (src : Slice U8) (k : Usize)
    (hk : k.val ≤ src.length) (h : off.val + src.length ≤ dst.length) :
    kpke.copy_bytes_loop dst off src k ⦃ d' =>
      d'.val = dst.val.setSlice! (off.val + k.val) (src.val.drop k.val) ⦄ := by
  unfold kpke.copy_bytes_loop
  dsimp only
  split
  · rename_i hlt
    have hkl : k.val < src.val.length := by scalar_tac
    step*
    rw [d'_post, s_post, Slice.set_val_eq, i2_post, k1_post, i1_post, List.drop_eq_getElem_cons hkl,
      setSlice_cons _ _ _ _ (by simp [Slice.length] at h ⊢; omega), Nat.add_assoc]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac), setSlice_nil]
termination_by src.length - k.val
decreasing_by scalar_decr_tac

@[step]
theorem copy_bytes_spec (dst : Slice U8) (off : Usize) (src : Slice U8)
    (h : off.val + src.length ≤ dst.length) :
    kpke.copy_bytes dst off src ⦃ d' => d'.val = dst.val.setSlice! off.val src.val ⦄ := by
  unfold kpke.copy_bytes
  step with copy_bytes_loop_spec dst off src 0#usize (by simp) h as ⟨d', hd'⟩
  simpa using hd'

theorem bytes_eq_loop_spec (a b : Slice U8) (k : Usize) (hl : a.length = b.length)
    (hk : k.val ≤ a.length) :
    kpke.bytes_eq_loop a b k ⦃ r => (r = true ↔ a.val.drop k.val = b.val.drop k.val) ⦄ := by
  unfold kpke.bytes_eq_loop
  dsimp only
  split
  · rename_i hlt
    have hka : k.val < a.val.length := by scalar_tac
    have hkb : k.val < b.val.length := by simp [Slice.length] at hl; omega
    step*
    · rename_i hne
      rw [List.drop_eq_getElem_cons hka, List.drop_eq_getElem_cons hkb]
      simp only [Bool.false_eq_true, false_iff]
      have hne' : i1 ≠ i2 := by simpa using hne
      rw [i1_post, i2_post] at hne'
      intro heq
      exact hne' (List.cons.inj heq).1
    · have hval : (a.val[k.val]).val = (b.val[k.val]).val := by
        by_contra hc; simp_all
      have hab : a.val[k.val] = b.val[k.val] := UScalar.eq_of_val_eq hval
      rw [r_post, k1_post]
      constructor
      · intro h
        rw [List.drop_eq_getElem_cons hka, List.drop_eq_getElem_cons hkb, hab, h]
      · intro h
        have := congrArg List.tail h
        simpa [List.tail_drop] using this
  · rename_i hge
    simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac), List.drop_of_length_le (by
      simp [Slice.length] at hl; scalar_tac)]
    simp
termination_by a.length - k.val
decreasing_by scalar_decr_tac

@[step]
theorem bytes_eq_spec (a b : Slice U8) (hl : a.length = b.length) :
    kpke.bytes_eq a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold kpke.bytes_eq
  step with bytes_eq_loop_spec a b 0#usize hl (by simp) as ⟨r, hr⟩
  simpa using hr

/-! ## Polynomial helpers -/

theorem fvals_set (q : Array U16 256#usize) (k : Usize) (c : U16) :
    fvals (q.set k c) = (fvals q).set k.val c.val := by
  simp [fvals, List.map_set]

theorem fvals_length (q : Array U16 256#usize) : (fvals q).length = 256 := by
  simp [fvals, ntt.length_val]

theorem fvals_get' (q : Array U16 256#usize) (k : Nat) (h : k < 256) :
    (fvals q)[k]'(by rw [fvals_length]; exact h) = (q.val[k]'(by rw [ntt.length_val]; exact h)).val := by
  simp [fvals]

theorem compress_poly_loop_spec (d : U32) (q : Array U16 256#usize) (k : Usize)
    (hd1 : 1 ≤ d.val) (hd : d.val ≤ 11) (hq : Wf q) (hk : k.val ≤ 256) :
    kpke.compress_poly_loop d q k ⦃ r =>
      Wf r ∧ fvals r = (fvals q).take k.val ++ ((fvals q).drop k.val).map (Spec.compress d.val) ⦄ := by
  unfold kpke.compress_poly_loop
  split
  · rename_i hlt
    have hk' : k.val < 256 := by simp only [ntt.N] at hlt; scalar_tac
    have hkl : k.val < q.val.length := by rw [ntt.length_val]; exact hk'
    have hqk := ntt.Wf_get hq k.val hkl
    have hp : 2 ^ d.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hd
    step*
    case hq => rw [a_post]; exact ntt.Wf_set hq (by omega)
    refine ⟨r_post, ?_⟩
    rw [r_post1, a_post, fvals_set, k1_post, i1_post, i_post, ← fvals_get' q k.val hk']
    exact ntt.take_set_map_drop (fvals q) (Spec.compress d.val) k.val (by rw [fvals_length]; exact hk')
  · rename_i hge
    simp only [WP.spec_ok]
    have : k.val = 256 := by simp only [ntt.N] at hge; scalar_tac
    rw [this, List.take_of_length_le (by rw [fvals_length]),
      List.drop_of_length_le (by rw [fvals_length]), List.map_nil, List.append_nil]
    exact ⟨hq, rfl⟩
termination_by 256 - k.val
decreasing_by scalar_decr_tac

@[step]
theorem compress_poly_spec (d : U32) (p : Array U16 256#usize) (hd1 : 1 ≤ d.val)
    (hd : d.val ≤ 11) (hp : Wf p) :
    kpke.compress_poly d p ⦃ r => fvals r = (fvals p).map (Spec.compress d.val) ⦄ := by
  unfold kpke.compress_poly
  step with compress_poly_loop_spec d p 0#usize hd1 hd hp (by simp) as ⟨r, _, hr⟩
  simpa using hr

theorem decompress_poly_loop_spec (d : U32) (q : Array U16 256#usize) (k : Usize)
    (hd1 : 1 ≤ d.val) (hd : d.val ≤ 11) (hq : Wf q)
    (hsuf : ∀ i, k.val ≤ i → (hi : i < 256) →
      (q.val[i]'(by rw [ntt.length_val]; exact hi)).val < 2 ^ d.val) (hk : k.val ≤ 256) :
    kpke.decompress_poly_loop d q k ⦃ r =>
      Wf r ∧ fvals r = (fvals q).take k.val ++ ((fvals q).drop k.val).map (Spec.decompress d.val) ⦄ := by
  unfold kpke.decompress_poly_loop
  split
  · rename_i hlt
    have hk' : k.val < 256 := by simp only [ntt.N] at hlt; scalar_tac
    have hqk := hsuf k.val (le_refl _) hk'
    step*
    case hq => rw [a_post]; exact ntt.Wf_set hq (by omega)
    case hsuf =>
      intro j hj hj'
      simp only [a_post, Aeneas.Std.Array.set_val_eq]
      rw [List.getElem_set_ne (by omega)]
      exact hsuf j (by omega) hj'
    refine ⟨r_post, ?_⟩
    rw [r_post1, a_post, fvals_set, k1_post, i1_post, i_post, ← fvals_get' q k.val hk']
    exact ntt.take_set_map_drop (fvals q) (Spec.decompress d.val) k.val (by rw [fvals_length]; exact hk')
  · rename_i hge
    simp only [WP.spec_ok]
    have : k.val = 256 := by simp only [ntt.N] at hge; scalar_tac
    rw [this, List.take_of_length_le (by rw [fvals_length]),
      List.drop_of_length_le (by rw [fvals_length]), List.map_nil, List.append_nil]
    exact ⟨hq, rfl⟩
termination_by 256 - k.val
decreasing_by scalar_decr_tac

/-- Decompress_d on all coefficients of a polynomial of d-bit values. -/
@[step]
theorem decompress_poly_spec (d : U32) (p : Array U16 256#usize) (hd1 : 1 ≤ d.val)
    (hd : d.val ≤ 11) (hp : ∀ x ∈ p.val, x.val < 2 ^ d.val) :
    kpke.decompress_poly d p ⦃ r => Wf r ∧ fvals r = (fvals p).map (Spec.decompress d.val) ⦄ := by
  unfold kpke.decompress_poly
  have hP : 2 ^ d.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hd
  have hw : Wf p := fun x hx => by have := hp x hx; omega
  step with decompress_poly_loop_spec d p 0#usize hd1 hd hw
    (fun i _ hi => hp _ (List.getElem_mem _)) (by simp) as ⟨r, hr, hr'⟩
  exact ⟨hr, by simpa using hr'⟩

/-! ## Vectors of polynomials -/


abbrev PolyVec (K : Usize) := Array (Array U16 256#usize) K

/-- The polynomials of a Rust vector. -/
def vecPoly {K : Usize} (v : PolyVec K) : List Spec.Poly := v.val.map toPoly

/-- All coefficients of all polynomials are canonical. -/
def WfV {K : Usize} (v : PolyVec K) : Prop := ∀ p ∈ v.val, Wf p

theorem toPoly_zero : toPoly (Array.repeat 256#usize 0#u16) = Spec.zeroPoly := by
  unfold toPoly Spec.zeroPoly
  rw [Array.repeat_val, List.map_replicate]
  congr 1

theorem Wf_zero : Wf (Array.repeat 256#usize 0#u16) := by
  intro x hx
  rw [Array.repeat_val] at hx
  simp [List.eq_of_mem_replicate hx]

private theorem multiply_ntts_dispatched_eq :
    ntt.multiply_ntts_dispatched = ntt.multiply_ntts := rfl

theorem dot_loop_spec {K : Usize} (a b : PolyVec K) (acc : Array U16 256#usize) (i : Usize)
    (ha : WfV a) (hb : WfV b) (hacc : Wf acc) (hi : i.val ≤ K.val) :
    kpke.dot_loop a b acc i ⦃ r =>
      Wf r ∧ toPoly r = ((List.zipWith Spec.multiplyNTTs (vecPoly a) (vecPoly b)).drop i.val).foldl
        Spec.polyAdd (toPoly acc) ⦄ := by
  unfold kpke.dot_loop
  simp only [multiply_ntts_dispatched_eq]
  split
  · rename_i hlt
    have hi' : i.val < K.val := by scalar_tac
    have hla : i.val < a.val.length := by simp; omega
    have hlb : i.val < b.val.length := by simp; omega
    have ha' := ha _ (List.getElem_mem hla)
    have hb' := hb _ (List.getElem_mem hlb)
    step*
    refine ⟨r_post, ?_⟩
    rw [r_post1, acc1_post1, product_post1, a1_post, a2_post, i1_post]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simp [vecPoly]; omega), List.foldl_cons]
    simp [vecPoly]
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = K.val := by scalar_tac
    rw [this, List.drop_of_length_le (by simp [vecPoly])]
    exact ⟨hacc, rfl⟩
termination_by K.val - i.val
decreasing_by scalar_decr_tac

/-- Σ_i a[i] ∘ b[i]. -/
@[step]
theorem dot_spec {K : Usize} (a b : PolyVec K) (ha : WfV a) (hb : WfV b) :
    kpke.dot a b ⦃ r => Wf r ∧ toPoly r = Spec.dotNTT (vecPoly a) (vecPoly b) ⦄ := by
  unfold kpke.dot
  step with dot_loop_spec a b _ 0#usize ha hb Wf_zero (by simp) as ⟨r, hr, hr'⟩
  refine ⟨hr, ?_⟩
  rw [hr', toPoly_zero]
  rfl

/-- SamplePolyCBD_2(PRF_2(s, b)). -/
@[step]
theorem sample_cbd_spec (P : Spec.Prims) (hP : PrimsOK P) (s : Array U8 32#usize) (b : U8) :
    kpke.sample_cbd s b ⦃ f => Wf f ∧ toPoly f = Spec.cbdPRF P (abytes s) b.val ⦄ := by
  unfold kpke.sample_cbd
  step with hP.prf s b as ⟨buf, hbuf⟩
  have hl : buf.to_slice.length = 64 * kpke.ETA.val := by
    rw [eta_val]; simp [Array.to_slice, Slice.length]
  step*
  refine ⟨f_post, ?_⟩
  rw [f_post1, eta_val, s1_post, Spec.cbdPRF, ← hbuf, bvals_to_slice]

/-! ## The matrix Â -/

abbrev Matrix (K : Usize) := Array (PolyVec K) K

/-- The polynomials of a Rust matrix. -/
def matPoly {K : Usize} (m : Matrix K) : List (List Spec.Poly) := m.val.map vecPoly

/-- All entries are canonical. -/
def WfM {K : Usize} (m : Matrix K) : Prop := ∀ row ∈ m.val, WfV row

theorem matPoly_length {K : Usize} (m : Matrix K) : (matPoly m).length = K.val := by simp [matPoly]

theorem vecPoly_length {K : Usize} (v : PolyVec K) : (vecPoly v).length = K.val := by simp [vecPoly]

theorem matPoly_set {K : Usize} (m : Matrix K) (i : Usize) (row : PolyVec K) :
    matPoly (m.set i row) = (matPoly m).set i.val (vecPoly row) := by
  simp [matPoly, List.map_set]

theorem vecPoly_set {K : Usize} (v : PolyVec K) (j : Usize) (p : Array U16 256#usize) :
    vecPoly (v.set j p) = (vecPoly v).set j.val (toPoly p) := by
  simp [vecPoly, List.map_set]

theorem getElem!_matPoly {K : Usize} (m : Matrix K) (i : Nat) (hi : i < K.val) :
    (matPoly m)[i]! = vecPoly (m.val[i]'(by simp; omega)) := by
  simp [matPoly, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < m.val.length by simp; omega)]

/-- Entry (i, j) of a matrix of polynomials. -/
def ment (L : List (List Spec.Poly)) (i j : Nat) : Spec.Poly := (L[i]!)[j]!

/-- The (i, j) entry of the specification's Â. -/
def sn (P : Spec.Prims) (ρ : List Nat) (i j : Nat) : Spec.Poly := P.SampleNTT (ρ ++ [j, i])

theorem WfM_set {K : Usize} {m : Matrix K} {i : Usize} {row : PolyVec K} (hm : WfM m) (hrow : WfV row) :
    WfM (m.set i row) := by
  intro r hr
  rw [Aeneas.Std.Array.set_val_eq] at hr
  rcases List.mem_or_eq_of_mem_set hr with h | h
  · exact hm r h
  · exact h ▸ hrow

theorem WfV_set {K : Usize} {v : PolyVec K} {j : Usize} {p : Array U16 256#usize} (hv : WfV v) (hp : Wf p) :
    WfV (v.set j p) := by
  intro r hr
  rw [Aeneas.Std.Array.set_val_eq] at hr
  rcases List.mem_or_eq_of_mem_set hr with h | h
  · exact hv r h
  · exact h ▸ hp

theorem gen_matrix_inner_spec {K : Usize} (hK : K.val ≤ 4) (P : Spec.Prims) (hP : PrimsOK P) (rho : Array U8 32#usize)
    (a : Matrix K) (i jj : Usize) (hi : i.val < K.val) (hjj : jj.val ≤ K.val) (ha : WfM a) :
    kpke.gen_matrix_loop0_loop0 rho a i jj ⦃ a' =>
      WfM a' ∧ ∀ i' < K.val, ∀ j' < K.val, ment (matPoly a') i' j' =
        if i' = i.val ∧ jj.val ≤ j' then sn P (abytes rho) i' j' else ment (matPoly a) i' j' ⦄ := by
  unfold kpke.gen_matrix_loop0_loop0
  split
  · rename_i hlt
    have hj' : jj.val < K.val := by scalar_tac
    have hrow := ha _ (List.getElem_mem (show i.val < a.val.length by simp; omega))
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step with hP.sample rho as ⟨a1, ha1, ha1'⟩
    step*
    case ha =>
      rw [index_mut_back_post, a3_post, a2_post]
      exact WfM_set ha (WfV_set hrow ha1)
    refine ⟨a'_post, fun i' hi' j' hj'' => ?_⟩
    have hsn : toPoly a1 = sn P (abytes rho) i.val jj.val := by
      rw [ha1', i1_post, i2_post]
      simp only [sn, UScalar.cast_val_eq, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [a'_post1 i' hi' j' hj'', index_mut_back_post, a3_post, a2_post, matPoly_set, vecPoly_set,
      jj1_post]
    unfold ment
    rw [getElem!_set']
    split_ifs with h1 h2 h3 h3 h2 h3
    all_goals first
      | rfl
      | omega
      | (subst_vars; rw [getElem!_set', ← getElem!_matPoly a _ hi]
         split_ifs <;> first
           | (simp_all; done)
           | omega
           | (rename_i hc
              obtain rfl : j' = jj.val := by omega
              simp only [List.getElem!_eq_getElem?_getD]
              rw [List.getElem?_set_self (by simp [vecPoly]; omega)]
              simp only [Option.getD_some, sn]
              rw [Nat.mod_eq_of_lt (show jj.val < 256 by omega),
                Nat.mod_eq_of_lt (show i.val < 256 by omega)]))
      | (simp_all [matPoly_length]; done)
      | (simp_all [matPoly_length]
         obtain rfl : j' = jj.val := by omega
         rw [List.getElem?_set_self (by simp [vecPoly]; omega)]
         simp only [Option.getD_some, sn]
         rw [Nat.mod_eq_of_lt (show jj.val < 256 by omega),
           Nat.mod_eq_of_lt (show i.val < 256 by omega)])
  · rename_i hge
    simp only [WP.spec_ok]
    have : jj.val = K.val := by scalar_tac
    refine ⟨ha, fun i' _ j' hj' => ?_⟩
    rw [if_neg (by omega)]
termination_by K.val - jj.val
decreasing_by scalar_decr_tac

theorem gen_matrix_outer_spec {K : Usize} (hK : K.val ≤ 4) (P : Spec.Prims) (hP : PrimsOK P) (rho : Array U8 32#usize)
    (a : Matrix K) (i : Usize) (hi : i.val ≤ K.val) (ha : WfM a) :
    kpke.gen_matrix_loop0 rho a i ⦃ a' =>
      WfM a' ∧ ∀ i' < K.val, ∀ j' < K.val, ment (matPoly a') i' j' =
        if i.val ≤ i' then sn P (abytes rho) i' j' else ment (matPoly a) i' j' ⦄ := by
  unfold kpke.gen_matrix_loop0
  split
  · rename_i hlt
    have hi' : i.val < K.val := by scalar_tac
    step with gen_matrix_inner_spec hK P hP rho a i 0#usize hi' (by simp) ha as ⟨a1, ha1, ha1'⟩
    step*
    refine ⟨a'_post, fun i' hi'' j' hj' => ?_⟩
    rw [a'_post1 i' hi'' j' hj', ha1' i' hi'' j' hj', i1_post]
    split_ifs <;> first | rfl | omega | simp_all
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = K.val := by scalar_tac
    exact ⟨ha, fun i' hi' j' _ => by rw [if_neg (by omega)]⟩
termination_by K.val - i.val
decreasing_by scalar_decr_tac

/-- Two 3 × 3 matrices of polynomials are equal if all their entries are. -/
theorem mat_ext {k : Nat} (L M : List (List Spec.Poly)) (hL : L.length = k) (hM : M.length = k)
    (hLr : ∀ r ∈ L, r.length = k) (hMr : ∀ r ∈ M, r.length = k)
    (h : ∀ i < k, ∀ j < k, ment L i j = ment M i j) : L = M := by
  apply List.ext_getElem (by rw [hL, hM])
  intro i h1 h2
  have hl1 := hLr _ (List.getElem_mem h1)
  have hl2 := hMr _ (List.getElem_mem h2)
  apply List.ext_getElem (by rw [hl1, hl2])
  intro j h3 h4
  have := h i (by omega) j (by omega)
  unfold ment at this
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4] using this

theorem WfM_zero {K : Usize} : WfM (Array.repeat K (Array.repeat K (Array.repeat 256#usize 0#u16))) := by
  intro r hr
  rw [Array.repeat_val] at hr
  rw [List.eq_of_mem_replicate hr]
  intro p hp
  rw [Array.repeat_val] at hp
  rw [List.eq_of_mem_replicate hp]
  exact Wf_zero

/-- Â[i][j] = SampleNTT(ρ ‖ j ‖ i). -/
@[step]
theorem gen_matrix_spec {p : Spec.ParameterSet} (P : Spec.Prims) (hP : PrimsOK P) (rho : Array U8 32#usize) :
    kpke.gen_matrix p.rank rho ⦃ m => WfM m ∧ matPoly m = Spec.genMatrixFor p P (abytes rho) ⦄ := by
  unfold kpke.gen_matrix
  step with gen_matrix_outer_spec (K := p.rank) (by simpa using p.k_le) P hP rho _ 0#usize (by simp) WfM_zero as ⟨m, hm, hm'⟩
  refine ⟨hm, mat_ext (k := p.k) _ _ (by simp [matPoly_length]) (by simp [Spec.genMatrixFor])
    (fun r hr => by simp [matPoly] at hr; obtain ⟨v, _, rfl⟩ := hr; simp [vecPoly_length])
    (fun r hr => by simp [Spec.genMatrixFor] at hr; obtain ⟨_, _, rfl⟩ := hr; simp)
    (fun i hi j hj => ?_)⟩
  rw [hm' i (by simpa using hi) j (by simpa using hj), if_pos (by simp)]
  simp [ment, Spec.genMatrixFor, sn, List.getElem!_eq_getElem?_getD, hi, hj]

/-! ## Writing chunks into byte buffers -/

theorem map_setSlice {α β : Type} (f : α → β) (l s : List α) (i : Nat) :
    (l.setSlice! i s).map f = (l.map f).setSlice! i (s.map f) := by
  simp [List.setSlice!, List.map_take, List.map_drop]

theorem setSlice_append {α : Type} (A B X : List α) (h : X.length ≤ B.length) :
    (A ++ B).setSlice! A.length X = A ++ X ++ B.drop X.length := by
  rw [setSlice_eq _ _ _ (by simp; omega)]
  simp [List.drop_append]

/-- Writing the (i+1)-th chunk of a list of chunks of length n. -/
theorem write_chunk {α : Type} (T : List (List α)) (E : List α) (n i : Nat)
    (hT : ∀ x ∈ T, x.length = n) (hi : i < T.length) (hE : n * (i + 1) ≤ E.length) :
    ((T.take i).flatten ++ E.drop (n * i)).setSlice! (n * i) T[i] =
      (T.take (i + 1)).flatten ++ E.drop (n * (i + 1)) := by
  have hlen : ((T.take i).flatten).length = n * i := by
    rw [List.length_flatten]
    have : ∀ x ∈ (T.take i), x.length = n := fun x hx => hT x (List.mem_of_mem_take hx)
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, List.length_take,
      Nat.min_eq_left (by omega), smul_eq_mul, Nat.mul_comm]
  have hTi := hT _ (List.getElem_mem hi)
  rw [← hlen, setSlice_append _ _ _ (by rw [hTi, List.length_drop]; rw [Nat.mul_succ] at hE; omega),
    hTi, List.drop_drop, List.take_succ_eq_append_getElem hi, List.flatten_append, hlen]
  simp [Nat.mul_succ, Nat.add_comm, List.append_assoc]

theorem vals_toPoly (f : Array U16 256#usize) (hf : Wf f) : Spec.vals (toPoly f) = fvals f := by
  unfold Spec.vals toPoly fvals
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hf x hx)]

/-- ByteEncode_12 of a polynomial's coefficients (FIPS 203 Algorithm 13 lines 19–20). -/
def enc12 (f : Spec.Poly) : List Nat := Spec.byteEncode 12 (Spec.vals f)

theorem enc12_length (f : Spec.Poly) : (enc12 f).length = 384 := by
  simp [enc12, byteEncode_length]

/-! ## Filling vectors -/

theorem vecPoly_get {K : Usize} (v : PolyVec K) (i : Nat) (hi : i < K.val) :
    (vecPoly v)[i]! = toPoly (v.val[i]'(by simp; omega)) := by
  simp [vecPoly, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < v.val.length by simp; omega)]

theorem vecPoly_set_get {K : Usize} (v : PolyVec K) (i : Usize) (p : Array U16 256#usize) (hi : i.val < K.val)
    (j : Nat) : (vecPoly (v.set i p))[j]! = if j = i.val then toPoly p else (vecPoly v)[j]! := by
  rw [vecPoly_set, getElem!_set']
  simp [vecPoly_length, hi]

theorem WfV_get {K : Usize} {v : PolyVec K} (hv : WfV v) (i : Nat) (hi : i < K.val) :
    Wf (v.val[i]'(by simp; omega)) := hv _ (List.getElem_mem _)

/-- A vector of three polynomials is determined by its entries. -/
theorem vec_ext {k : Nat} (L : List Spec.Poly) (F : Nat → Spec.Poly) (hL : L.length = k)
    (h : ∀ i < k, L[i]! = F i) : L = (List.range k).map F := by
  apply List.ext_getElem (by simp [hL])
  intro i h1 h2
  have := h i (by omega)
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simp [this]

theorem WfV_zero {K : Usize} : WfV (Array.repeat K (Array.repeat 256#usize 0#u16)) := by
  intro p hp
  rw [Array.repeat_val] at hp
  rw [List.eq_of_mem_replicate hp]
  exact Wf_zero

/-- ŝ (Algorithm 13, lines 8–11): v[i] ← NTT(SamplePolyCBD(PRF(σ, i))) for i from `i` on. -/
theorem keygen_loop0_spec {K : Usize} (hK : K.val ≤ 4) (P : Spec.Prims) (hP : PrimsOK P) (sigma : Array U8 32#usize)
    (v : PolyVec K) (i : Usize) (hv : WfV v) (hi : i.val ≤ K.val) :
    kpke.kpke_keygen_loop0 sigma v i ⦃ r => WfV r ∧ ∀ i' < K.val, (vecPoly r)[i']! =
      if i.val ≤ i' then Spec.ntt (Spec.cbdPRF P (abytes sigma) i') else (vecPoly v)[i']! ⦄ := by
  unfold kpke.kpke_keygen_loop0
  split
  · rename_i hlt
    have hi' : i.val < K.val := by scalar_tac
    step as ⟨i1, i1_post⟩
    step with sample_cbd_spec P hP sigma i1 as ⟨f, hf, hf'⟩
    have hset : ∀ (w : PolyVec K) (p : Array U16 256#usize), (w.set i p).val[i.val]'(by simp; omega) = p := by
      intro w p; simp [Aeneas.Std.Array.set_val_eq]
    step*
    case hv => rw [index_mut_back_post, s1_post]; exact WfV_set (WfV_set hv hf) a2_post
    have ha1 : a1 = f := by rw [a1_post]; simp only [s1_post, hset]
    refine ⟨r_post, fun i' hi'' => ?_⟩
    rw [r_post1 i' hi'', index_mut_back_post, vecPoly_set_get _ _ _ hi', i2_post]
    by_cases e : i' = i.val
    · subst e
      rw [if_pos rfl, if_pos (le_refl _), a2_post1, ha1, hf', i1_post]
      simp [UScalar.cast_val_eq, UScalarTy.numBits, Nat.mod_eq_of_lt (show i.val < 256 by omega)]
    · rw [if_neg e, s1_post, vecPoly_set_get _ _ _ hi', if_neg e]
      by_cases e2 : i.val + 1 ≤ i' <;> simp [e2] <;> omega
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = K.val := by scalar_tac
    exact ⟨hv, fun i' hi' => by rw [if_neg (by omega)]⟩
termination_by K.val - i.val
decreasing_by scalar_decr_tac

/-- ê: v[i] ← NTT(SamplePolyCBD(PRF(σ, 3 + i))) for i from `i` on. -/
theorem keygen_loop1_spec {K : Usize} (hK : K.val ≤ 4) (P : Spec.Prims) (hP : PrimsOK P) (sigma : Array U8 32#usize)
    (v : PolyVec K) (i : Usize) (hv : WfV v) (hi : i.val ≤ K.val) :
    kpke.kpke_keygen_loop1 sigma v i ⦃ r => WfV r ∧ ∀ i' < K.val, (vecPoly r)[i']! =
      if i.val ≤ i' then Spec.ntt (Spec.cbdPRF P (abytes sigma) (K.val + i')) else (vecPoly v)[i']! ⦄ := by
  unfold kpke.kpke_keygen_loop1
  split
  · rename_i hlt
    have hi' : i.val < K.val := by scalar_tac
    have hK := K_val
    step as ⟨i0, i0_post⟩
    have hc := UScalar.cast_inBounds_spec .U8 i0 (by scalar_tac)
    step with hc as ⟨i1, i1_post⟩
    step with sample_cbd_spec P hP sigma i1 as ⟨f, hf, hf'⟩
    have hset : ∀ (w : PolyVec K) (p : Array U16 256#usize), (w.set i p).val[i.val]'(by simp; omega) = p := by
      intro w p; simp [Aeneas.Std.Array.set_val_eq]
    step*
    case hv => rw [index_mut_back_post, e1_post]; exact WfV_set (WfV_set hv hf) a2_post
    have ha1 : a1 = f := by rw [a1_post]; simp only [e1_post, hset]
    refine ⟨r_post, fun i' hi'' => ?_⟩
    rw [r_post1 i' hi'', index_mut_back_post, vecPoly_set_get _ _ _ hi', i3_post]
    by_cases e : i' = i.val
    · subst e
      rw [if_pos rfl, if_pos (le_refl _), a2_post1, ha1, hf', i1_post]
      simp [i0_post, K_val]
    · rw [if_neg e, e1_post, vecPoly_set_get _ _ _ hi', if_neg e]
      by_cases e2 : i.val + 1 ≤ i' <;> simp [e2] <;> omega
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = K.val := by scalar_tac
    exact ⟨hv, fun i' hi' => by rw [if_neg (by omega)]⟩
termination_by K.val - i.val
decreasing_by scalar_decr_tac

/-- ŷ (Algorithm 14, lines 9–12): the same loop as for ŝ, with r for σ. -/
theorem encrypt_loop1_spec {K : Usize} (hK : K.val ≤ 4) (P : Spec.Prims) (hP : PrimsOK P) (sigma : Array U8 32#usize)
    (v : PolyVec K) (i : Usize) (hv : WfV v) (hi : i.val ≤ K.val) :
    kpke.kpke_encrypt_loop1 sigma i v ⦃ r => WfV r ∧ ∀ i' < K.val, (vecPoly r)[i']! =
      if i.val ≤ i' then Spec.ntt (Spec.cbdPRF P (abytes sigma) i') else (vecPoly v)[i']! ⦄ := by
  unfold kpke.kpke_encrypt_loop1
  split
  · rename_i hlt
    have hi' : i.val < K.val := by scalar_tac
    step as ⟨i1, i1_post⟩
    step with sample_cbd_spec P hP sigma i1 as ⟨f, hf, hf'⟩
    have hset : ∀ (w : PolyVec K) (p : Array U16 256#usize), (w.set i p).val[i.val]'(by simp; omega) = p := by
      intro w p; simp [Aeneas.Std.Array.set_val_eq]
    step*
    case hv => rw [index_mut_back_post, y1_post]; exact WfV_set (WfV_set hv hf) a2_post
    have ha1 : a1 = f := by rw [a1_post]; simp only [y1_post, hset]
    refine ⟨r_post, fun i' hi'' => ?_⟩
    rw [r_post1 i' hi'', index_mut_back_post, vecPoly_set_get _ _ _ hi', i2_post]
    by_cases e : i' = i.val
    · subst e
      rw [if_pos rfl, if_pos (le_refl _), a2_post1, ha1, hf', i1_post]
      simp [UScalar.cast_val_eq, UScalarTy.numBits, Nat.mod_eq_of_lt (show i.val < 256 by omega)]
    · rw [if_neg e, y1_post, vecPoly_set_get _ _ _ hi', if_neg e]
      by_cases e2 : i.val + 1 ≤ i' <;> simp [e2] <;> omega
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = K.val := by scalar_tac
    exact ⟨hv, fun i' hi' => by rw [if_neg (by omega)]⟩
termination_by K.val - i.val
decreasing_by scalar_decr_tac

/-! ## K-PKE.KeyGen -/

/-- The encodings of t̂ = Â ∘ ŝ + ê (Algorithm 13, lines 18–19). -/
def tEnc {K : Usize} (a : Matrix K) (s e : PolyVec K) : List (List Nat) :=
  (List.range K.val).map fun i =>
    enc12 (Spec.polyAdd (Spec.dotNTT (matPoly a)[i]! (vecPoly s)) (vecPoly e)[i]!)

/-- The encodings of ŝ (Algorithm 13, line 20). -/
def sEnc {K : Usize} (s : PolyVec K) : List (List Nat) := (vecPoly s).map enc12

theorem tEnc_length {K : Usize} (a : Matrix K) (s e : PolyVec K) : (tEnc a s e).length = K.val := by simp [tEnc]
theorem sEnc_length {K : Usize} (s : PolyVec K) : (sEnc s).length = K.val := by simp [sEnc, vecPoly_length]

theorem tEnc_chunks {K : Usize} (a : Matrix K) (s e : PolyVec K) : ∀ x ∈ tEnc a s e, x.length = 384 := by
  intro x hx; simp only [tEnc, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact enc12_length _
theorem sEnc_chunks {K : Usize} (s : PolyVec K) : ∀ x ∈ sEnc s, x.length = 384 := by
  intro x hx; simp only [sEnc, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact enc12_length _

theorem Wf_lt12 {f : Array U16 256#usize} (hf : Wf f) : ∀ x ∈ f.val, x.val < 2 ^ (12#u32).val := by
  intro x hx; have := hf x hx; simp; omega

theorem abytes_setSlice {n : Usize} (a : Array U8 n) (b : Array U8 n) (i : Nat) (s : Slice U8)
    (h : b.val = a.val.setSlice! i s.val) : abytes b = (abytes a).setSlice! i (bvals s) := by
  simp [abytes, bvals, h, map_setSlice]

theorem keygen_loop2_spec {p : Spec.ParameterSet} (a : Matrix p.rank) (s e : PolyVec p.rank) (i : Usize) (ek : Array U8 p.ekSize)
    (dk : Array U8 p.dkPkeSize) (E D : List Nat) (hE : E.length = p.ekLen) (hD : D.length = p.dkPkeLen)
    (ha : WfM a) (hs : WfV s) (he : WfV e) (hi : i.val ≤ p.k)
    (hek : abytes ek = ((tEnc a s e).take i.val).flatten ++ E.drop (384 * i.val))
    (hdk : abytes dk = ((sEnc s).take i.val).flatten ++ D.drop (384 * i.val)) :
    kpke.kpke_keygen_loop2 a s e i ek dk ⦃ ek' dk' =>
      abytes ek' = (tEnc a s e).flatten ++ E.drop p.dkPkeLen ∧
      abytes dk' = (sEnc s).flatten ++ D.drop p.dkPkeLen ⦄ := by
  unfold kpke.kpke_keygen_loop2
  split
  · rename_i hlt
    have hk := p.k_le
    have hi' : i.val < p.k := by scalar_tac
    have hai := ha _ (List.getElem_mem (show i.val < a.val.length by simp; omega))
    have hei := WfV_get he i.val hi'
    have hsi := WfV_get hs i.val hi'
    step*
    all_goals try (first
      | exact Wf_lt12 t1_post
      | (rw [a3_post]; exact Wf_lt12 hsi)
      | (rw [s1_post1, i3_post, i2_post, i1_post]; simp; omega)
      | (rw [s3_post1, i4_post, i2_post, i1_post]; simp; omega))
    case hek =>
      have hb : bvals s2 = (tEnc a s e)[i.val]'(by simpa [tEnc_length] using hi') := by
        simp only [tEnc, List.getElem_map, List.getElem_range]
        rw [getElem!_matPoly a _ hi', vecPoly_get e _ hi', enc12, ← a1_post, ← t_post1,
          ← a2_post, ← t1_post1, vals_toPoly t1 t1_post, ← s2_post]
        rfl
      rw [abytes_setSlice ek _ _ s2 (s1_post2 s2), i1_post, hek, hb, i2_post,
        write_chunk _ _ _ _ (tEnc_chunks a s e) (by simpa [tEnc_length] using hi') (by rw [hE, ekLen, dkPkeLen]; omega)]
    case hdk =>
      have hb : bvals s4 = (sEnc s)[i.val]'(by simpa [sEnc_length] using hi') := by
        simp only [sEnc, List.getElem_map]
        rw [enc12, show (vecPoly s)[i.val]'(by simpa [vecPoly_length] using hi') = toPoly a3 by
              rw [a3_post]; simp [vecPoly],
          vals_toPoly a3 (by rw [a3_post]; exact hsi), ← s4_post]
        rfl
      rw [abytes_setSlice dk _ _ s4 (s3_post2 s4), i1_post, hdk, hb, i2_post,
        write_chunk _ _ _ _ (sEnc_chunks s) (by simpa [sEnc_length] using hi') (by rw [hD, dkPkeLen]; omega)]
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = p.k := by scalar_tac
    rw [this, List.take_of_length_le (by simp [tEnc_length])] at hek
    rw [this, List.take_of_length_le (by simp [sEnc_length])] at hdk
    exact ⟨hek, hdk⟩
termination_by p.k - i.val
decreasing_by scalar_decr_tac

theorem abytes_repeat {n : Usize} : abytes (Array.repeat n 0#u8) = List.replicate n.val 0 := by
  simp [abytes, Array.repeat_val, List.map_replicate]

theorem vecPoly_eq_of {K : Usize} (v : PolyVec K) (F : Nat → Spec.Poly)
    (h : ∀ i' < K.val, (vecPoly v)[i']! = if 0 ≤ i' then F i' else (vecPoly (Array.repeat K (Array.repeat 256#usize 0#u16)))[i']!) :
    vecPoly v = (List.range K.val).map F :=
  vec_ext _ _ (vecPoly_length v) (fun i hi => by rw [h i hi, if_pos (Nat.zero_le _)])

/-- K-PKE.KeyGen (Algorithm 13). -/
@[step]
theorem kpke_keygen_spec_for (p : Spec.ParameterSet) (P : Spec.Prims) (hP : PrimsOK P) (d : Array U8 32#usize) :
    kpke.kpke_keygen p.rank p.ekSize p.dkPkeSize d ⦃ ek dk => (abytes ek, abytes dk) = Spec.kpkeKeyGenFor p P (abytes d) ⦄ := by
  unfold kpke.kpke_keygen
  have hK := p.k_le
  step*
  have hgin : bvals s3 = abytes d ++ [p.k] := by
    have h2 : s2.val = d.val ++ [0#u8] := by
      rw [s2_post, s_post, s1_post, Array.repeat_val, setSlice_eq _ _ _ (by simp)]
      simp [Array.to_slice]
    rw [s3_post, bvals_to_slice, gin2_post, to_slice_mut_back_post]
    simp only [abytes, Aeneas.Std.Array.set_val_eq]
    rw [Array.from_slice_val _ _ (by rw [h2]; simp), h2]
    simp [List.set_append_right, i_post, UScalar.cast_val_eq, UScalarTy.numBits, Nat.mod_eq_of_lt (show p.k < 256 by omega)]
  step with hP.g s3 as ⟨rho, sigma, hrho, hsigma⟩
  step*
  step with keygen_loop0_spec (K := p.rank) (by simpa using hK) P hP sigma _ 0#usize WfV_zero (by simp) as ⟨sv, hsv, hsv'⟩
  step with keygen_loop1_spec (K := p.rank) (by simpa using hK) P hP sigma _ 0#usize WfV_zero (by simp) as ⟨ev, hev, hev'⟩
  step*
  step with keygen_loop2_spec (p := p) a sv ev 0#usize
    (Array.repeat p.ekSize 0#u8) (Array.repeat p.dkPkeSize 0#u8)
    (List.replicate p.ekLen 0) (List.replicate p.dkPkeLen 0)
    List.length_replicate List.length_replicate a_post hsv hev (by simp) (by simp [abytes_repeat]) (by simp [abytes_repeat])
    as ⟨ek1, dk1, hek1, hdk1⟩
  step*
  case h =>
    simp [Slice.length, s8_post, s9_post, Array.val_to_slice, ekLen]
  have hT : ((tEnc a sv ev).flatten).length = p.dkPkeLen := by
    rw [List.length_flatten, List.map_congr_left (tEnc_chunks a sv ev), List.map_const',
      tEnc_length, p.rank_val]; simp [dkPkeLen, Nat.mul_comm]
  have hek : abytes (to_slice_mut_back1 s10) = (tEnc a sv ev).flatten ++ abytes rho := by
    have h1 : (to_slice_mut_back1 s10).val = s10.val := by
      rw [to_slice_mut_back1_post, Array.from_slice_val _ _ (by
        rw [s10_post, List.length_setSlice!, s8_post]; exact ek1.property)]
    have h2 : s9.val = rho.val := by rw [s9_post]; simp [Array.to_slice]
    simp only [abytes, h1, s10_post, s8_post, h2, map_setSlice, p.dkPkeSize_val]
    change (abytes ek1).setSlice! p.dkPkeLen (abytes rho) = _
    have hr : (abytes rho).length = 32 := by simp [abytes]
    have hz : List.drop 32 (List.drop p.dkPkeLen (List.replicate p.ekLen (0 : Nat))) = [] := by
      rw [List.drop_drop, List.drop_eq_nil_of_le (by simp [ekLen, ctLen])]
    rw [hek1, ← hT, setSlice_append _ _ _ (by rw [hr, List.length_drop, List.length_replicate, ekLen]; omega),
      hT, hr, hz, List.append_nil]
    rfl
  have hdk : abytes dk1 = (sEnc sv).flatten := by
    rw [hdk1, List.drop_replicate]; simp
  have hsv2 : vecPoly sv = (List.range p.k).map fun i => Spec.ntt (Spec.cbdPRF P (abytes sigma) i) :=
    by simpa only [p.rank_val] using vecPoly_eq_of _ _ hsv'
  have hev2 : vecPoly ev = (List.range p.k).map fun i =>
      Spec.ntt (Spec.cbdPRF P (abytes sigma) (p.k + i)) := by simpa only [p.rank_val] using vecPoly_eq_of _ _ hev'
  rw [hek, hdk]
  rw [hgin] at hrho hsigma
  unfold Spec.kpkeKeyGenFor
  rcases hG : P.G (abytes d ++ [p.k]) with ⟨rho', sigma'⟩
  simp only [hG] at hrho hsigma ⊢
  rw [← hrho, ← hsigma]
  simp only [tEnc, sEnc, Spec.encodeVec, a_post1, hsv2, hev2, List.map_map, enc12, p.rank_val,
    Function.comp_def]

/-! ## K-PKE.Encrypt -/

theorem toPoly_eq (f : Array U16 256#usize) : toPoly f = (fvals f).map (fun (x : Nat) => (x : Spec.Zq)) := by
  simp [toPoly, fvals]

theorem bvals_slice {n : Usize} (a : Array U8 n) (s : Slice U8) (lo hi : Nat)
    (h : s.val = a.val.slice lo hi) : bvals s = Spec.chunk (abytes a) lo (hi - lo) := by
  simp [bvals, h, List.slice, Spec.chunk, abytes, List.map_take, List.map_drop]

/-- ByteDecode_12 into Z_q (Algorithm 14 line 2, Algorithm 15 line 5). -/
def dec12 (B : List Nat) : Spec.Poly := (Spec.byteDecode 12 B).map (fun (x : Nat) => (x : Spec.Zq))

theorem Wf_of_dec12 {f : Array U16 256#usize} (h : ∀ x ∈ f.val, x.val < decMod (12#u32).val) : Wf f := by
  intro x hx; have := h x hx; simpa [decMod] using this

/-- t̂[i] ← ByteDecode_12(ek[384i : 384(i+1)]) for i from `i` on. -/
theorem encrypt_loop0_spec {p : Spec.ParameterSet} (ek : Array U8 p.ekSize) (t : PolyVec p.rank) (i : Usize) (ht : WfV t)
    (hi : i.val ≤ p.k) :
    kpke.kpke_encrypt_loop0 ek t i ⦃ r => WfV r ∧ ∀ i' < p.k, (vecPoly r)[i']! =
      if i.val ≤ i' then dec12 (Spec.chunk (abytes ek) (384 * i') 384) else (vecPoly t)[i']! ⦄ := by
  unfold kpke.kpke_encrypt_loop0
  split
  · rename_i hlt
    have hk := p.k_le
    have hi' : i.val < p.k := by scalar_tac
    have hsl : ∀ (s : Slice U8) (a b : Nat), s.val = List.slice a b ek.to_slice.val →
        s.val = List.slice a b ek.val := fun s a b h => by rw [h, Array.val_to_slice]
    step*
    case hlen => scalar_tac
    case ht => rw [a1_post]; exact WfV_set ht (Wf_of_dec12 a_post1)
    refine ⟨r_post, fun i' hi'' => ?_⟩
    rw [r_post1 i' hi'', a1_post, vecPoly_set_get _ _ _ hi', i2_post]
    by_cases e : i' = i.val
    · subst e
      rw [if_pos rfl, if_pos (le_refl _), toPoly_eq, a_post, bvals_slice ek s _ _ (hsl _ _ _ s_post), i3_post,
        i1_post, i2_post]
      simp [dec12, Nat.mul_succ]
    · rw [if_neg e]
      by_cases e2 : i.val + 1 ≤ i' <;> simp [e2] <;> omega
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = p.k := by scalar_tac
    exact ⟨ht, fun i' hi' => by rw [if_neg (by omega)]⟩
termination_by p.k - i.val
decreasing_by scalar_decr_tac

/-- Column i of Â. -/
def col {K : Usize} (a : Matrix K) (i : Nat) : List Spec.Poly := (matPoly a).map (·[i]!)

/-- Σ_jj Â[jj][i] ∘ ŷ[jj] (Algorithm 14, line 19), from jj on. -/
theorem encrypt_inner_spec {K : Usize} (i : Usize) (a : Matrix K) (y : PolyVec K) (u : Array U16 256#usize)
    (jj : Usize) (hi : i.val < K.val) (ha : WfM a) (hy : WfV y) (hu : Wf u) (hjj : jj.val ≤ K.val) :
    kpke.kpke_encrypt_loop2_loop0 i a y u jj ⦃ r => Wf r ∧ toPoly r =
      ((List.zipWith Spec.multiplyNTTs (col a i.val) (vecPoly y)).drop jj.val).foldl
        Spec.polyAdd (toPoly u) ⦄ := by
  unfold kpke.kpke_encrypt_loop2_loop0
  simp only [multiply_ntts_dispatched_eq]
  split
  · rename_i hlt
    have hj' : jj.val < K.val := by scalar_tac
    have hrow := ha _ (List.getElem_mem (show jj.val < a.val.length by simp; omega))
    have hai := WfV_get hrow i.val hi
    have hyj := WfV_get hy jj.val hj'
    step*
    refine ⟨r_post, ?_⟩
    rw [r_post1, u1_post1, product_post1, a2_post, a1_post, a3_post, jj1_post]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simp [col, matPoly, vecPoly]; omega), List.foldl_cons]
    have hlen : i.val < (a.val[jj.val]'(by simp; omega)).val.length := by simp; omega
    simp [col, matPoly, vecPoly, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  · rename_i hge
    simp only [WP.spec_ok]
    have : jj.val = K.val := by scalar_tac
    rw [this, List.drop_of_length_le (by simp [col, matPoly, vecPoly])]
    exact ⟨hu, rfl⟩
termination_by K.val - jj.val
decreasing_by scalar_decr_tac

theorem compress_bound {d : Nat} {r p : Array U16 256#usize}
    (h : fvals r = (fvals p).map (Spec.compress d)) : ∀ x ∈ r.val, x.val < 2 ^ d := by
  intro x hx
  have : x.val ∈ fvals r := List.mem_map_of_mem hx
  rw [h, List.mem_map] at this
  obtain ⟨y, _, hy⟩ := this
  rw [← hy, Spec.compress]
  exact Nat.mod_lt _ (by positivity)

/-- ByteEncode_d(Compress_d(f)) (Algorithm 14, lines 22–23). -/
def encC (d : Nat) (f : Spec.Poly) : List Nat :=
  Spec.byteEncode d (f.map (fun x => Spec.compress d x.val))

theorem encC_length (d : Nat) (f : Spec.Poly) : (encC d f).length = 32 * d := by
  simp [encC, byteEncode_length]

theorem encC_eq {d : Nat} {r p : Array U16 256#usize} (hp : Wf p)
    (h : fvals r = (fvals p).map (Spec.compress d)) :
    Spec.byteEncode d (fvals r) = encC d (toPoly p) := by
  rw [h, ← vals_toPoly p hp, encC, Spec.vals, List.map_map]
  rfl

/-- The encodings c1 of u (Algorithm 14, lines 19 and 22). -/
def uEnc (p : Spec.ParameterSet) (P : Spec.Prims) (a : Matrix p.rank) (y : PolyVec p.rank) (r : List Nat) : List (List Nat) :=
  (List.range p.k).map fun i =>
    encC p.du (Spec.polyAdd (Spec.nttInv (Spec.dotNTT (col a i) (vecPoly y))) (Spec.cbdPRF P r (p.k + i)))

theorem uEnc_length (p : Spec.ParameterSet) (P : Spec.Prims) (a : Matrix p.rank) (y : PolyVec p.rank) (r : List Nat) :
    (uEnc p P a y r).length = p.k := by simp [uEnc]

theorem uEnc_chunks (p : Spec.ParameterSet) (P : Spec.Prims) (a : Matrix p.rank) (y : PolyVec p.rank) (r : List Nat) :
    ∀ x ∈ uEnc p P a y r, x.length = p.uBytes := by
  intro x hx; simp only [uEnc, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; simp [encC_length, uBytes]


private theorem u_offset_bounds (p : Spec.ParameterSet) {i : Nat} (hi : i < p.k) :
    p.uBytes * i ≤ p.uBytes * (i + 1) ∧ p.uBytes * (i + 1) ≤ p.c1Len ∧
      p.c1Len ≤ p.ctLen := by
  exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega),
    Nat.le_add_right ..⟩

private theorem u_stride_length (p : Spec.ParameterSet) (i : Nat) :
    p.uBytes * (i + 1) - p.uBytes * i = p.uBytes := by
  rw [Nat.mul_succ, Nat.add_sub_cancel_left]

theorem encrypt_loop2_spec {p : Spec.ParameterSet} (P : Spec.Prims) (hP : PrimsOK P) (r : Array U8 32#usize) (i : Usize)
    (a : Matrix p.rank) (y : PolyVec p.rank) (ct : Array U8 p.ctSize) (C : List Nat) (hC : C.length = p.ctLen)
    (ha : WfM a) (hy : WfV y) (hi : i.val ≤ p.k)
    (hct : abytes ct = ((uEnc p P a y (abytes r)).take i.val).flatten ++ C.drop (p.uBytes * i.val)) :
    kpke.kpke_encrypt_loop2 p.du32 r i a y p.uSize ct ⦃ ct' =>
      abytes ct' = (uEnc p P a y (abytes r)).flatten ++ C.drop p.c1Len ⦄ := by
  unfold kpke.kpke_encrypt_loop2
  split
  · rename_i hlt
    have hk := p.k_le
    have hi' : i.val < p.k := by scalar_tac
    have hK := p.rank_val
    have hDU := p.du32_val
    have hwidth := p.du_bounds
    obtain ⟨hoff0, hoff1, hoff2⟩ := u_offset_bounds p hi'
    have hmax : p.ctLen ≤ Usize.max := by simpa using usize_bound p.ctSize
    have hstride := u_stride_length p i.val
    step with encrypt_inner_spec i a y _ 0#usize hi' ha hy Wf_zero (by simp) as ⟨u1, hw1, hu1'⟩
    step as ⟨u2, hu2, hu2'⟩
    step as ⟨i0, i0_post⟩
    have hc := UScalar.cast_inBounds_spec .U8 i0 (by scalar_tac)
    step with hc as ⟨i1, i1_post⟩
    step with sample_cbd_spec P hP r i1 as ⟨f, hf, hf'⟩
    step as ⟨u3, hu3, hu3'⟩
    step with wipe_poly_spec
    step with compress_poly_spec p.du32 u3 (by omega) (by omega) hu3 as ⟨u4, hu4⟩
    step*
    case hf => exact compress_bound hu4
    case hlen => rw [s_post1, i5_post, i4_post, i3_post, p.uSize_val, hstride, hDU]; rfl
    case hct =>
      have hb : bvals s1 = (uEnc p P a y (abytes r))[i.val]'(by rw [uEnc_length]; exact hi') := by
        simp only [uEnc, List.getElem_map, List.getElem_range]
        have hu4' := hu4; rw [hDU] at hu4'
        rw [bvals, s1_post, hDU, encC_eq hu3 hu4', hu3', hu2', hu1', toPoly_zero, hf', i1_post, i0_post, hK]
        rfl
      rw [abytes_setSlice ct _ _ s1 (s_post2 s1), i3_post, p.uSize_val, hct, hb, i4_post,
        write_chunk _ _ _ _ (uEnc_chunks p P a y _) (by rw [uEnc_length]; exact hi') (by omega)]
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = p.k := by scalar_tac
    rw [this, List.take_of_length_le (by simp [uEnc_length])] at hct
    exact hct
termination_by p.k - i.val
decreasing_by scalar_decr_tac

theorem getElem!_map_range {α : Type} [Inhabited α] (F : Nat → α) (n i : Nat) (h : i < n) :
    ((List.range n).map F)[i]! = F i := by
  simp [List.getElem!_eq_getElem?_getD, h]

theorem vecPoly_of {K : Usize} (v : PolyVec K) (F : Nat → Spec.Poly) (i : Usize) (hi : i.val = 0)
    (v0 : PolyVec K) (h : ∀ i' < K.val, (vecPoly v)[i']! = if i.val ≤ i' then F i' else (vecPoly v0)[i']!) :
    vecPoly v = (List.range K.val).map F :=
  vec_ext _ _ (vecPoly_length v) (fun j hj => by rw [h j hj, if_pos (by omega)])

/-- K-PKE.Encrypt (Algorithm 14). -/
@[step]
theorem kpke_encrypt_spec_for (p : Spec.ParameterSet) (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 p.ekSize)
    (m r : Array U8 32#usize) :
    kpke.kpke_encrypt p.rank p.du32 p.dv32 p.dkPkeSize p.ctSize ek m r ⦃ c =>
      abytes c = Spec.kpkeEncryptFor p P (abytes ek) (abytes m) (abytes r) ⦄ := by
  unfold kpke.kpke_encrypt
  have hK := p.rank_val
  have hk := p.k_le
  have hdu := p.du_bounds
  have hdv := p.dv_bounds
  have hDV := p.dv32_val
  step with encrypt_loop0_spec (p := p) ek _ 0#usize WfV_zero (by simp) as ⟨t1, ht1, ht1'⟩
  step*
  all_goals try (simp only [Slice.length, Array.val_to_slice, len_arr, p.ekSize_val, p.dkPkeSize_val, ekLen]; omega)
  step with encrypt_loop1_spec (K := p.rank) (by simpa using p.k_le) P hP r _ 0#usize WfV_zero (by simp) as ⟨y1, hy1, hy1'⟩
  step as ⟨w, hw⟩
  step as ⟨stride, hstride⟩
  have hs : stride = p.uSize := by
    apply UScalar.eq_of_val_eq
    rw [hstride, hw, U32.cast_Usize_val_eq, p.du32_val, p.uSize_val]
    rfl
  rw [hs]
  step with encrypt_loop2_spec (p := p) P hP r 0#usize a1 y1 (Array.repeat p.ctSize 0#u8) (List.replicate p.ctLen 0) List.length_replicate
    a1_post hy1 (by simp) (by simp [abytes_repeat]) as ⟨ct1, hct1⟩
  step as ⟨v, hv, hv'⟩
  step with wipe_polyvec_spec
  step as ⟨v1, hv1, hv1'⟩
  step as ⟨i2, i2_post⟩
  have hc := UScalar.cast_inBounds_spec .U8 i2 (by scalar_tac)
  step with hc as ⟨nonce, hnonce⟩
  step with sample_cbd_spec P hP r nonce as ⟨e2, he2, he2'⟩
  step as ⟨v2, hv2, hv2'⟩
  step with wipe_poly_spec
  step as ⟨s3, s3_post⟩
  step as ⟨mu, hmu, hmu'⟩
  have hmu2 : ∀ x ∈ mu.val, x.val < 2 ^ (1#u32).val := by
    intro x hx; have := hmu' x hx; simpa [decMod] using this
  step with decompress_poly_spec 1#u32 mu (by simp) (by simp) hmu2 as ⟨mu1, hmu1, hmu1'⟩
  have hct_len : p.c1Len ≤ p.ctLen := Nat.le_add_right ..
  have hmul : p.uSize.val * p.rank.val = p.c1Len := by simp [c1Len]
  have hmax : p.ctLen ≤ Usize.max := by simpa using usize_bound p.ctSize
  have hfit : p.c1Len ≤ Usize.max := by omega
  have hvlen : p.ctLen - p.c1Len = 32 * p.dv := by simp [ctLen, vBytes]
  step*
  case hf => have := compress_bound v4_post; rw [hDV] at this ⊢; exact this
  -- ρ = ek[p.dkPkeLen : p.ekLen]
  have hrho : abytes (to_slice_mut_back s2) = Spec.chunk (abytes ek) p.dkPkeLen 32 := by
    have hs1 : s1.val.length = 32 := by
      have := s1_post1; simp only [Slice.length] at this; rw [this, p.ekSize_val, p.dkPkeSize_val, ekLen]; omega
    have h2 : s2.val = s1.val := by
      rw [s2_post, s_post, Array.repeat_val, setSlice_eq _ _ _ (by simp [hs1])]
      simp [hs1]
    have h1 : (to_slice_mut_back s2).val = s1.val := by
      rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [h2, hs1]; rfl), h2]
    have := bvals_slice ek s1 p.dkPkeLen p.ekLen
      (by rw [s1_post, Array.val_to_slice, p.dkPkeSize_val, p.ekSize_val])
    rw [show p.ekLen - p.dkPkeLen = 32 by simp [ekLen]] at this
    simp only [abytes, h1]
    exact this
  -- c = c1 ‖ c2
  have hDV' := v4_post; rw [hDV] at hDV'
  have hb : bvals s5 = encC p.dv (toPoly v3) := by
    rw [bvals, s5_post, hDV, encC_eq v3_post hDV']
  have hct : abytes (index_mut_back s5) = (uEnc p P a1 y1 (abytes r)).flatten ++ encC p.dv (toPoly v3) := by
    have hU : ((uEnc p P a1 y1 (abytes r)).flatten).length = p.c1Len := by
      rw [List.length_flatten, List.map_congr_left (uEnc_chunks p P a1 y1 _), List.map_const',
        uEnc_length]; simp [c1Len, Nat.mul_comm]
    have hl : (encC p.dv (toPoly v3)).length = p.vBytes := by rw [encC_length]; rfl
    have hz : List.drop p.vBytes (List.drop p.c1Len (List.replicate p.ctLen (0 : Nat))) = [] := by
      rw [List.drop_drop, List.drop_eq_nil_of_le (by simp [ekLen, ctLen])]
    rw [abytes_setSlice ct1 _ _ s5 (s4_post2 s5), i3_post, hmul, hct1, hb, ← hU,
      setSlice_append _ _ _ (by rw [hl, List.length_drop, List.length_replicate, hU, ctLen]; omega),
      hU, hl, hz, List.append_nil]
  rw [hct]
  have hy2 := vecPoly_of y1 _ 0#usize rfl _ hy1'
  rw [p.rank_val] at hy2
  have ht2 := vecPoly_of t1 _ 0#usize rfl _ ht1'
  rw [p.rank_val] at ht2
  unfold Spec.kpkeEncryptFor
  simp only [Spec.encodeVec]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [uEnc, List.map_map]
    refine congrArg List.flatten ?_
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply, encC, col, a1_post1, hrho, hy2, getElem!_map_range _ _ _ hi]
  · rw [encC, v3_post1, hv2', hv1', hv', he2', hnonce, i2_post, hK, ht2, hy2, toPoly_eq mu1, hmu1',
      hmu, s3_post, bvals_to_slice, List.map_map]
    rfl

/-- ŝ[i] ← ByteDecode_12(dk[384i : 384(i+1)]) (Algorithm 15, line 5). -/
theorem decrypt_loop1_spec {p : Spec.ParameterSet} (ek : Array U8 p.dkPkeSize) (t : PolyVec p.rank) (i : Usize) (ht : WfV t)
    (hi : i.val ≤ p.k) :
    kpke.kpke_decrypt_loop1 ek i t ⦃ r => WfV r ∧ ∀ i' < p.k, (vecPoly r)[i']! =
      if i.val ≤ i' then dec12 (Spec.chunk (abytes ek) (384 * i') 384) else (vecPoly t)[i']! ⦄ := by
  unfold kpke.kpke_decrypt_loop1
  split
  · rename_i hlt
    have hk := p.k_le
    have hi' : i.val < p.k := by scalar_tac
    have hsl : ∀ (s : Slice U8) (a b : Nat), s.val = List.slice a b ek.to_slice.val →
        s.val = List.slice a b ek.val := fun s a b h => by rw [h, Array.val_to_slice]
    step*
    case hlen => scalar_tac
    case ht => rw [a1_post]; exact WfV_set ht (Wf_of_dec12 a_post1)
    refine ⟨r_post, fun i' hi'' => ?_⟩
    rw [r_post1 i' hi'', a1_post, vecPoly_set_get _ _ _ hi', i2_post]
    by_cases e : i' = i.val
    · subst e
      rw [if_pos rfl, if_pos (le_refl _), toPoly_eq, a_post, bvals_slice ek s1 _ _ (hsl _ _ _ s1_post), i3_post,
        i1_post, i2_post]
      simp [dec12, Nat.mul_succ]
    · rw [if_neg e]
      by_cases e2 : i.val + 1 ≤ i' <;> simp [e2] <;> omega
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = p.k := by scalar_tac
    exact ⟨ht, fun i' hi' => by rw [if_neg (by omega)]⟩
termination_by p.k - i.val
decreasing_by scalar_decr_tac

/-- Decompress_d(ByteDecode_d(B)) (Algorithm 15, lines 3–4). -/
def decC (d : Nat) (B : List Nat) : Spec.Poly :=
  (Spec.byteDecode d B).map (fun b => (Spec.decompress d b : Spec.Zq))

/-- û[i] ← NTT(Decompress_du(ByteDecode_du(c[320i : 320(i+1)]))) for i from `i` on. -/
theorem decrypt_loop0_spec {p : Spec.ParameterSet} (ct : Array U8 p.ctSize) (u : PolyVec p.rank) (i : Usize) (hu : WfV u)
    (hi : i.val ≤ p.k) :
    kpke.kpke_decrypt_loop0 p.du32 ct p.uSize u i ⦃ r => WfV r ∧ ∀ i' < p.k, (vecPoly r)[i']! =
      if i.val ≤ i' then Spec.ntt (decC p.du (Spec.chunk (abytes ct) (p.uBytes * i') p.uBytes))
      else (vecPoly u)[i']! ⦄ := by
  unfold kpke.kpke_decrypt_loop0
  split
  · rename_i hlt
    have hk := p.k_le
    have hi' : i.val < p.k := by scalar_tac
    have hDU := p.du32_val
    have hwidth := p.du_bounds
    obtain ⟨hoff0, hoff1, hoff2⟩ := u_offset_bounds p hi'
    have hmax : p.ctLen ≤ Usize.max := by simpa using usize_bound p.ctSize
    have hstride := u_stride_length p i.val
    have hsl : ∀ (s : Slice U8) (a b : Nat), s.val = List.slice a b ct.to_slice.val →
        s.val = List.slice a b ct.val := fun s a b h => by rw [h, Array.val_to_slice]
    have hset : ∀ (w : PolyVec p.rank) (p : Array U16 256#usize), (w.set i p).val[i.val]'(by simp; omega) = p := by
      intro w p; simp [Aeneas.Std.Array.set_val_eq]
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step as ⟨i3, i3_post⟩
    step as ⟨s, s_post, s_post1⟩
    step as ⟨a, ha, ha'⟩
    · rw [s_post1, i3_post, i2_post, i1_post, p.uSize_val, hstride, hDU]; rfl
    have hne : p.du ≠ 12 := by omega
    have hab : ∀ x ∈ a.val, x.val < 2 ^ p.du32.val := by
      intro x hx; have := ha' x hx; simpa [decMod, hne] using this
    have hpow : 2 ^ p.du ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hwidth.2
    have hwa : Wf a := fun x hx => by
      have hb := hab x hx
      rw [hDU] at hb
      change x.val < 3329
      omega
    step*
    all_goals try (rw [a1_post, u1_post, hset]; exact hab)
    case hu =>
      rw [index_mut_back1_post, index_mut_back_post, u1_post]
      exact WfV_set (WfV_set (WfV_set hu hwa) a2_post) a4_post
    case hf => rw [a3_post, index_mut_back_post, hset]; exact a2_post
    have ha1 : a1 = a := by rw [a1_post, u1_post, hset]
    have ha3 : a3 = a2 := by rw [a3_post, index_mut_back_post, hset]
    refine ⟨r_post, fun i' hi'' => ?_⟩
    rw [r_post1 i' hi'', index_mut_back1_post, vecPoly_set_get _ _ _ hi', i2_post]
    by_cases e : i' = i.val
    · subst e
      rw [if_pos rfl, if_pos (le_refl _), a4_post1, ha3, toPoly_eq, a2_post1, ha1, ha,
        bvals_slice ct s _ _ (hsl _ _ _ s_post), i3_post, i1_post, i2_post, p.uSize_val, hstride, hDU]
      simp [decC, List.map_map, Function.comp_def]
    · rw [if_neg e, index_mut_back_post, vecPoly_set_get _ _ _ hi', if_neg e, u1_post,
        vecPoly_set_get _ _ _ hi', if_neg e]
      by_cases e2 : i.val + 1 ≤ i' <;> simp [e2] <;> omega
  · rename_i hge
    simp only [WP.spec_ok]
    have : i.val = p.k := by scalar_tac
    exact ⟨hu, fun i' hi' => by rw [if_neg (by omega)]⟩
termination_by p.k - i.val
decreasing_by scalar_decr_tac

set_option maxHeartbeats 400000 in
/-- K-PKE.Decrypt (Algorithm 15). -/
@[step]
theorem kpke_decrypt_spec_for (p : Spec.ParameterSet) (dk : Array U8 p.dkPkeSize) (ct : Array U8 p.ctSize) :
    kpke.kpke_decrypt p.rank p.du32 p.dv32 dk ct ⦃ m => abytes m = Spec.kpkeDecryptFor p (abytes dk) (abytes ct) ⦄ := by
  unfold kpke.kpke_decrypt
  have hdu := p.du_bounds
  have hdv := p.dv_bounds
  have hct_len : p.c1Len ≤ p.ctLen := Nat.le_add_right ..
  have hmul : p.uSize.val * p.rank.val = p.c1Len := by simp [c1Len]
  have hmax : p.ctLen ≤ Usize.max := by simpa using usize_bound p.ctSize
  have hfit : p.c1Len ≤ Usize.max := by omega
  step as ⟨w, hw⟩
  step as ⟨stride, hstride⟩
  have hs : stride = p.uSize := by
    apply UScalar.eq_of_val_eq
    rw [hstride, hw, U32.cast_Usize_val_eq, p.du32_val, p.uSize_val]
    rfl
  rw [hs]
  have hDV := p.dv32_val
  step with decrypt_loop0_spec (p := p) ct _ 0#usize WfV_zero (by simp) as ⟨u1, hu1, hu1'⟩
  step as ⟨i, i_post⟩
  step as ⟨s, s_post, s_post1⟩
  step as ⟨v, hv, hv'⟩
  · rw [s_post1, p.ctSize_val, i_post, hmul, ctLen, p.dv32_val, vBytes]; omega
  have hne : p.dv ≠ 12 := by omega
  have hvb : ∀ x ∈ v.val, x.val < 2 ^ p.dv32.val := by
    intro x hx; have := hv' x hx; simpa [decMod, hne] using this
  step with decompress_poly_spec p.dv32 v (by omega) (by omega) hvb as ⟨v1, hv1, hv1'⟩
  step with decrypt_loop1_spec (p := p) dk _ 0#usize WfV_zero (by simp) as ⟨s2, hs2, hs2'⟩
  step*
  case hf => have := compress_bound w1_post; simpa using this
  have hl : s4.val.length = 32 := by
    have := congrArg List.length s4_post; simp [byteEncode_length] at this; exact this
  have hm : abytes (to_slice_mut_back s4) = encC 1 (toPoly w) := by
    rw [abytes, to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [hl]; rfl), s4_post,
      encC_eq w_post w1_post]
  rw [hm]
  have hu2 := vecPoly_of u1 _ 0#usize rfl _ hu1'
  have hs3 := vecPoly_of s2 _ 0#usize rfl _ hs2'
  have hsl : s.val = List.slice p.c1Len p.ctLen ct.val := by rw [s_post, Array.val_to_slice, i_post, hmul, p.ctSize_val]
  have hchunk := bvals_slice ct s _ _ hsl
  rw [show p.ctLen - p.c1Len = p.vBytes by simp [ctLen]] at hchunk
  simp only [Spec.kpkeDecryptFor, encC, w_post1, su1_post1, su_post1, toPoly_eq v1, hv1', hv,
    hchunk, hu2, hs3, hDV, p.rank_val, dec12, decC, List.map_map, Function.comp_def]

/-! ## ML-KEM internal algorithms -/

theorem abytes_from_slice {n : Usize} (a : Array U8 n) (s : Slice U8) (h : s.val.length = n.val) :
    abytes (a.from_slice s) = bvals s := by
  simp [abytes, bvals, Array.from_slice_val _ _ h]

/-- Copying `src` into a slice view of `a` at `off`. -/
theorem copy_into {n : Usize} (a : Array U8 n) (s s' src : Slice U8) (off : Nat)
    (hs : s.val = a.val) (h' : s'.val = s.val.setSlice! off src.val) :
    bvals s' = (abytes a).setSlice! off (bvals src) ∧ s'.val.length = n.val := by
  refine ⟨?_, ?_⟩
  · simp [bvals, abytes, h', hs, map_setSlice]
  · rw [h', List.length_setSlice!, hs]; simp

theorem abytes_length {n : Usize} (a : Array U8 n) : (abytes a).length = n.val := by
  simp [abytes]

theorem fill2 {α : Type} (L A B : List α) (h : L.length = A.length + B.length) :
    (L.setSlice! 0 A).setSlice! A.length B = A ++ B := by
  rw [setSlice_eq L A 0 (by omega)]
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  rw [setSlice_append A _ B (by simp; omega), List.drop_drop, List.drop_eq_nil_of_le (by omega),
    List.append_nil]

theorem fill4 {α : Type} (L A B C D : List α)
    (h : L.length = A.length + B.length + C.length + D.length) :
    (((L.setSlice! 0 A).setSlice! A.length B).setSlice! (A.length + B.length) C).setSlice!
      (A.length + B.length + C.length) D = A ++ B ++ C ++ D := by
  rw [setSlice_eq L A 0 (by omega)]
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  rw [setSlice_append A _ B (by simp; omega)]
  rw [show A.length + B.length = (A ++ B).length by simp, setSlice_append (A ++ B) _ C (by simp; omega)]
  rw [show (A ++ B).length + C.length = (A ++ B ++ C).length by simp only [List.length_append],
    setSlice_append (A ++ B ++ C) _ D (by simp; omega)]
  rw [List.drop_drop, List.drop_drop, List.drop_drop, List.drop_eq_nil_of_le (by omega),
    List.append_nil]

/-- ML-KEM.KeyGen_internal (Algorithm 16). -/
@[step]
theorem keygen_internal_spec_for (p : Spec.ParameterSet) (P : Spec.Prims) (hP : PrimsOK P) (d z : Array U8 32#usize) :
    kpke.keygen_internal_for p.rank p.ekSize p.dkPkeSize p.dkSize d z ⦃ ek dk =>
      (abytes ek, abytes dk) = Spec.keyGenInternalFor p P (abytes d) (abytes z) ⦄ := by
  unfold kpke.keygen_internal_for
  have hLayout : p.dkLen = p.dkPkeLen + p.ekLen + 64 := rfl
  have hmax : p.dkLen ≤ Usize.max := by simpa using usize_bound p.dkSize
  step with kpke_keygen_spec_for p P hP d as ⟨ek, dkp, hkg⟩
  step*
  case h => simp only [Slice.length, s1_post, s2_post, Array.val_to_slice, len_arr,
      p.dkSize_val, p.dkPkeSize_val]; scalar_tac
  case h => simp only [Slice.length, s5_post, s6_post, Array.val_to_slice, len_arr,
      p.dkSize_val, p.dkPkeSize_val, p.ekSize_val]; scalar_tac
  step with hP.h s9 as ⟨hk, hhk⟩
  step*
  case h => simp only [Slice.length, s8_post, s10_post, Array.val_to_slice, len_arr,
      p.dkSize_val, i_post, p.dkPkeSize_val, p.ekSize_val]; scalar_tac
  case h => simp only [Slice.length, s12_post, s13_post, Array.val_to_slice, len_arr,
      p.dkSize_val, i1_post]; scalar_tac
  have e1 := copy_into _ s1 s3 s2 0 s1_post s3_post
  have h3 : abytes (to_slice_mut_back s3) = bvals s3 := by
    rw [to_slice_mut_back_post]; exact abytes_from_slice _ _ e1.2
  have e2 := copy_into (to_slice_mut_back s3) s5 s7 s6 p.dkPkeLen s5_post (by rw [s7_post, p.dkPkeSize_val])
  have h7 : abytes (to_slice_mut_back1 s7) = bvals s7 := by
    rw [to_slice_mut_back1_post]; exact abytes_from_slice _ _ e2.2
  have e3 := copy_into (to_slice_mut_back1 s7) s8 s11 s10 (p.dkPkeLen + p.ekLen) s8_post
    (by rw [s11_post, i_post, p.dkPkeSize_val, p.ekSize_val])
  have h11 : abytes (to_slice_mut_back2 s11) = bvals s11 := by
    rw [to_slice_mut_back2_post]; exact abytes_from_slice _ _ e3.2
  have e4 := copy_into (to_slice_mut_back2 s11) s12 s14 s13 (p.dkLen - 32) s12_post
    (by rw [s14_post, i1_post, p.dkSize_val])
  have h14 : abytes (to_slice_mut_back3 s14) = bvals s14 := by
    rw [to_slice_mut_back3_post]; exact abytes_from_slice _ _ e4.2
  rw [h14, e4.1, h11, e3.1, h7, e2.1, h3, e1.1, abytes_repeat, s2_post, s6_post, s10_post, s13_post,
    bvals_to_slice, bvals_to_slice, bvals_to_slice, bvals_to_slice]
  have l1 : (abytes dkp).length = p.dkPkeLen := by simp [abytes]
  have l2 : (abytes ek).length = p.ekLen := by simp [abytes]
  have l3 : (abytes hk).length = 32 := by simp [abytes]
  have hf := fill4 (List.replicate (p.dkSize).val 0) (abytes dkp) (abytes ek) (abytes hk) (abytes z)
    (by rw [List.length_replicate, l1, l2, l3, abytes_length, p.dkSize_val]; rfl)
  rw [l1, l2, l3] at hf
  simp only [p.dkSize_val] at hf ⊢
  rw [show p.dkLen - 32 = p.dkPkeLen + p.ekLen + 32 by omega, hf]
  unfold Spec.keyGenInternalFor
  rw [← hkg, hhk, s9_post, bvals_to_slice]

theorem bvals_inj (s t : Slice U8) : bvals s = bvals t ↔ s.val = t.val := by
  constructor
  · intro h
    apply List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy)
    exact h
  · intro h; rw [bvals, bvals, h]

/-- The check of §7.2 for chunk i. -/
def chunkValid (ek : List Nat) (i : Nat) : Prop :=
  Spec.byteEncode 12 (Spec.byteDecode 12 (Spec.chunk ek (384 * i) 384)) = Spec.chunk ek (384 * i) 384

theorem ek_chunk_iff {p : Spec.ParameterSet} (ek : Array U8 p.ekSize) (i : Nat) (chunk s1 : Slice U8)
    (a : Array U16 256#usize)
    (hchunk : chunk.val = List.slice (384 * i) (384 * (i + 1)) ek.val)
    (ha : fvals a = Spec.byteDecode 12 (bvals chunk))
    (hs1 : s1.val.map (·.val) = Spec.byteEncode 12 (fvals a)) :
    s1.val = chunk.val ↔ chunkValid (abytes ek) i := by
  rw [← bvals_inj, bvals, hs1, ha, bvals_slice ek chunk _ _ hchunk, chunkValid,
    show 384 * (i + 1) - 384 * i = 384 by omega]

theorem check_ek_loop_spec {p : Spec.ParameterSet} (ek : Array U8 p.ekSize) (buf : Array U8 384#usize) (i : Usize)
    (hi : i.val ≤ p.k) :
    kpke.check_ek_loop p.rank ek buf i ⦃ b =>
      (b = true ↔ ∀ i', i.val ≤ i' → i' < p.k → chunkValid (abytes ek) i') ⦄ := by
  unfold kpke.check_ek_loop
  split
  · rename_i hlt
    have hk := p.k_le
    have hi' : i.val < p.k := by scalar_tac
    have hsl : ∀ (s : Slice U8) (a b : Nat), s.val = List.slice a b ek.to_slice.val →
        s.val = List.slice a b ek.val := fun s a b h => by rw [h, Array.val_to_slice]
    have hb12 : ∀ (a : Array U16 256#usize), (∀ x ∈ a.val, x.val < decMod 12) →
        ∀ x ∈ a.val, x.val < 2 ^ (12#u32).val := by
      intro a h x hx; have := h x hx; simp [decMod] at this ⊢; omega
    step*
    all_goals try (exact hb12 _ a_post1)
    all_goals try (rw [s_post]; simp)
    all_goals try (rw [s2_post, chunk_post1, i3_post, i2_post, i1_post]; simp [Array.to_slice, Slice.length]; omega)
    all_goals try (rw [chunk_post1, i3_post, i2_post, i1_post]; simp; omega)
    all_goals
      have hs1l : s1.val.length = 384 := by
        have := congrArg List.length s1_post; simp [byteEncode_length] at this; exact this
      have hs2 : s2.val = s1.val := by
        rw [s2_post, Array.val_to_slice, to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [hs1l]; rfl)]
      have hkey := ek_chunk_iff ek i.val chunk s1 a (by rw [hsl _ _ _ chunk_post, i3_post, i2_post, i1_post])
        a_post s1_post
    · rename_i hbe hv
      rw [b_post]
      constructor
      · intro h i' h1 h2
        by_cases e : i' = i.val
        · subst e; exact hkey.mp (hs2 ▸ hbe.mp hv)
        · exact h i' (by omega) h2
      · intro h i' h1 h2; exact h i' (by omega) h2
    · rename_i hv
      simp only [Bool.false_eq_true, false_iff]
      intro h
      exact hv (b_post.mpr (by rw [hs2]; exact hkey.mpr (h i.val (le_refl _) hi')))
  · rename_i hge
    simp only [WP.spec_ok, true_iff]
    have : i.val = p.k := by scalar_tac
    intro i' h1 h2; omega
termination_by p.k - i.val
decreasing_by scalar_decr_tac

/-- The encapsulation key check (§7.2). -/
@[step]
theorem check_ek_spec_for (p : Spec.ParameterSet) (ek : Array U8 p.ekSize) :
    kpke.check_ek p.rank ek ⦃ b => (b = true ↔ Spec.ekValidFor p (abytes ek)) ⦄ := by
  unfold kpke.check_ek
  step with check_ek_loop_spec (p := p) ek _ 0#usize (by simp) as ⟨b, hb⟩
  rw [hb]
  simp [Spec.ekValidFor, chunkValid]

/-- ML-KEM.Encaps_internal (Algorithm 17) with the check of §7.2. -/
@[step]
theorem encaps_internal_spec_for (p : Spec.ParameterSet) (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 p.ekSize)
    (m : Array U8 32#usize) :
    kpke.encaps_internal_for p.rank p.du32 p.dv32 p.dkPkeSize p.ctSize ek m ⦃ o =>
      o.map (fun kc => (abytes kc.1, abytes kc.2)) = Spec.encapsInternalFor p P (abytes ek) (abytes m) ⦄ := by
  unfold kpke.encaps_internal_for
  step as ⟨b, hb⟩
  split
  · rename_i hbt
    have hv := hb.mp hbt
    step*
    step with hP.h s4 as ⟨hk, hhk⟩
    step*
    step with hP.g s7 as ⟨key, r, hkey, hr⟩
    step*
    have e1 := copy_into _ s s2 s1 0 s_post s2_post
    have h2 : abytes (to_slice_mut_back s2) = bvals s2 := by
      rw [to_slice_mut_back_post]; exact abytes_from_slice _ _ e1.2
    have e2 := copy_into (to_slice_mut_back s2) s3 s6 s5 32 s3_post s6_post
    have h6 : abytes (to_slice_mut_back1 s6) = bvals s6 := by
      rw [to_slice_mut_back1_post]; exact abytes_from_slice _ _ e2.2
    have hgin : bvals s7 = abytes m ++ P.H (abytes ek) := by
      have l1 : (abytes m).length = 32 := by simp [abytes]
      have hf := fill2 (List.replicate (64#usize).val 0) (abytes m) (abytes hk)
        (by rw [List.length_replicate, l1, abytes_length]; rfl)
      rw [l1] at hf
      rw [s7_post, bvals_to_slice, h6, e2.1, h2, e1.1, abytes_repeat, s1_post, s5_post,
        bvals_to_slice, bvals_to_slice, hf, hhk, s4_post, bvals_to_slice]
    rw [hgin] at hkey hr
    unfold Spec.encapsInternalFor
    rw [if_pos hv]
    rcases hG : P.G (abytes m ++ P.H (abytes ek)) with ⟨K, r'⟩
    rw [hG] at hkey hr
    simp only at hkey hr ⊢
    simp only [Option.map_some, ct_post, hr, hkey]
  · rename_i hbf
    have hv : ¬ Spec.ekValidFor p (abytes ek) := fun h => hbf (hb.mpr h)
    simp only [WP.spec_ok, Option.map_none]
    unfold Spec.encapsInternalFor
    rw [if_neg hv]

theorem abytes_inj {n : Usize} (a b : Array U8 n) : abytes a = abytes b ↔ a = b := by
  constructor
  · intro h
    apply Aeneas.Std.Array.ext
    exact List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy) h
  · intro h; rw [h]

/-- A fresh array filled by one `copy_bytes` at offset 0. -/
theorem copy_fresh {n : Usize} (s s' src : Slice U8) (hs : s.val = (Array.repeat n 0#u8).val)
    (h' : s'.val = s.val.setSlice! 0 src.val) (hl : src.val.length = n.val) :
    abytes ((Array.repeat n 0#u8).from_slice s') = bvals src := by
  have e := copy_into _ s s' src 0 hs h'
  rw [abytes_from_slice _ _ e.2, e.1, abytes_repeat, setSlice_eq _ _ _ (by simp [bvals, hl])]
  simp [bvals, hl]

/-- A fresh array filled by two `copy_bytes`: src1 at 0, then src2 right after it. -/
theorem copy_fresh2 {n : Usize} (s s' t t' src1 src2 : Slice U8)
    (hs : s.val = (Array.repeat n 0#u8).val) (h1 : s'.val = s.val.setSlice! 0 src1.val)
    (ht : t.val = ((Array.repeat n 0#u8).from_slice s').val)
    (h2 : t'.val = t.val.setSlice! src1.val.length src2.val)
    (hl : src1.val.length + src2.val.length = n.val) :
    abytes (((Array.repeat n 0#u8).from_slice s').from_slice t') = bvals src1 ++ bvals src2 := by
  have e1 := copy_into _ s s' src1 0 hs h1
  have e2 := copy_into _ t t' src2 _ ht h2
  rw [abytes_from_slice _ _ e2.2, e2.1, abytes_from_slice _ _ e1.2, e1.1, abytes_repeat]
  have := fill2 (List.replicate n.val 0) (bvals src1) (bvals src2)
    (by rw [List.length_replicate, bvals_length, bvals_length]; exact hl.symm)
  rw [bvals_length] at this
  exact this

/-- ML-KEM.Decaps_internal (Algorithm 18) with the hash check of §7.3. -/
@[step]
theorem decaps_internal_spec_for (p : Spec.ParameterSet) (P : Spec.Prims) (hP : PrimsOK P) (dk : Array U8 p.dkSize)
    (ct : Array U8 p.ctSize) :
    kpke.decaps_internal_for p.rank p.du32 p.dv32 p.ekSize p.dkPkeSize p.jSize dk ct ⦃ o =>
      o.map abytes = Spec.decapsInternalFor p P (abytes dk) (abytes ct) ⦄ := by
  unfold kpke.decaps_internal_for
  have hLayout : p.dkLen = p.dkPkeLen + p.ekLen + 64 := rfl
  have hmax : p.dkLen ≤ Usize.max := by simpa using usize_bound p.dkSize
  step*
  all_goals try
    (first
    | (simp only [Slice.length, s_post, show s1.val.length = _ from s1_post1, len_arr,
        p.dkPkeSize_val, Nat.sub_zero]; scalar_tac)
    | (simp only [Slice.length, s3_post, show s4.val.length = _ from s4_post1,
        len_arr, i_post, p.ekSize_val, p.dkPkeSize_val]; scalar_tac)
    | (simp only [Slice.length, s6_post, show s7.val.length = _ from s7_post1,
        len_arr, i1_post, i_post, p.dkSize_val, p.dkPkeSize_val, p.ekSize_val]; scalar_tac)
    | (simp only [Slice.length, s9_post, show s10.val.length = _ from s10_post1,
        len_arr, i1_post, p.dkSize_val]; scalar_tac))
  have hsl : ∀ (s : Slice U8) (a b : Nat), s.val = List.slice a b dk.to_slice.val →
      s.val = List.slice a b dk.val := fun s a b h => by rw [h, Array.val_to_slice]
  have len : ∀ (s : Slice U8) (n : Nat), s.length = n → s.val.length = n := fun s n h => h
  have hdkp : abytes (to_slice_mut_back s2) = Spec.chunk (abytes dk) 0 p.dkPkeLen := by
    rw [to_slice_mut_back_post, copy_fresh s s2 s1 s_post s2_post
      (by simpa using len s1 _ s1_post1),
      bvals_slice dk s1 0 p.dkPkeLen (by simpa using hsl _ _ _ s1_post), Nat.sub_zero]
  have hek : abytes (to_slice_mut_back1 s5) = Spec.chunk (abytes dk) p.dkPkeLen p.ekLen := by
    rw [to_slice_mut_back1_post, copy_fresh s3 s5 s4 s3_post s5_post
      (by rw [len s4 _ s4_post1, i_post]; simp),
      bvals_slice dk s4 p.dkPkeLen (p.dkPkeLen + p.ekLen) (by rw [hsl _ _ _ s4_post, i_post, p.dkPkeSize_val, p.ekSize_val]), Nat.add_sub_cancel_left]
  have hhh : abytes (to_slice_mut_back2 s8) = Spec.chunk (abytes dk) (p.dkPkeLen + p.ekLen) 32 := by
    rw [to_slice_mut_back2_post, copy_fresh s6 s8 s7 s6_post s8_post
      (by rw [len s7 _ s7_post1, i1_post, i_post]; simp [hLayout] <;> omega),
      bvals_slice dk s7 (p.dkPkeLen + p.ekLen) (p.dkLen - 32) (by rw [hsl _ _ _ s7_post, i1_post, i_post, p.dkSize_val, p.dkPkeSize_val, p.ekSize_val])]
    congr 1
    omega
  have hz : abytes (to_slice_mut_back3 s11) = Spec.chunk (abytes dk) (p.dkLen - 32) 32 := by
    rw [to_slice_mut_back3_post, copy_fresh s9 s11 s10 s9_post s11_post
      (by rw [len s10 _ s10_post1, i1_post]; simp [hLayout] <;> omega),
      bvals_slice dk s10 (p.dkLen - 32) p.dkLen (by rw [hsl _ _ _ s10_post, i1_post, p.dkSize_val])]
    congr 1
    omega
  step with hP.h s12 as ⟨hk, hhk⟩
  step as ⟨s13, s13_post⟩
  step as ⟨s14, s14_post⟩
  step as ⟨b, b_post⟩
  have hcond : b = true ↔ P.H (Spec.chunk (abytes dk) p.dkPkeLen p.ekLen) = Spec.chunk (abytes dk) (p.dkPkeLen + p.ekLen) 32 := by
    rw [b_post, s13_post, s14_post, Array.val_to_slice, Array.val_to_slice, ← Aeneas.Std.Array.eq_iff,
      ← abytes_inj, hhk, hhh, s12_post, bvals_to_slice, hek]
  have hdec : Spec.decapsInternalFor p P (abytes dk) (abytes ct) =
      if P.H (Spec.chunk (abytes dk) p.dkPkeLen p.ekLen) ≠ Spec.chunk (abytes dk) (p.dkPkeLen + p.ekLen) 32 then none else
        let m' := Spec.kpkeDecryptFor p (Spec.chunk (abytes dk) 0 p.dkPkeLen) (abytes ct)
        let (K', r') := P.G (m' ++ Spec.chunk (abytes dk) (p.dkPkeLen + p.ekLen) 32)
        let Kbar := P.J (Spec.chunk (abytes dk) (p.dkLen - 32) 32 ++ abytes ct)
        let c' := Spec.kpkeEncryptFor p P (Spec.chunk (abytes dk) p.dkPkeLen p.ekLen) m' r'
        some (if abytes ct ≠ c' then Kbar else K') := by
    unfold Spec.decapsInternalFor; rfl
  rw [hdec]
  split
  · rename_i hbt
    rw [if_neg (by rw [not_not]; exact hcond.mp hbt)]
    step*
    step with hP.g s22 as ⟨key, r, hkey, hr⟩
    step*
    all_goals try
      (first
      | (simp only [Slice.length, s24_post, s25_post, Array.val_to_slice, len_arr,
          p.jSize_val]; scalar_tac)
      | (simp only [Slice.length, s27_post, s28_post, Array.val_to_slice, len_arr,
          p.ctSize_val, p.jSize_val]; scalar_tac))
    step with hP.j s30 as ⟨rej, hrej⟩
    step*
    have hgin : bvals s22 = abytes m ++ Spec.chunk (abytes dk) (p.dkPkeLen + p.ekLen) 32 := by
      rw [s22_post, bvals_to_slice, to_slice_mut_back5_post, to_slice_mut_back4_post,
        copy_fresh2 s16 s18 s19 s21 s17 s20 s16_post s18_post
          (by rw [s19_post, to_slice_mut_back4_post])
          (by rw [s21_post, s17_post, Array.val_to_slice, len_arr]; rfl)
          (by rw [s17_post, s20_post, Array.val_to_slice, Array.val_to_slice, len_arr, len_arr]; rfl),
        s17_post, s20_post, bvals_to_slice, bvals_to_slice, hhh]
    have hjin : bvals s30 = Spec.chunk (abytes dk) (p.dkLen - 32) 32 ++ abytes ct := by
      rw [s30_post, bvals_to_slice, to_slice_mut_back7_post, to_slice_mut_back6_post,
        copy_fresh2 s24 s26 s27 s29 s25 s28 s24_post s26_post
          (by rw [s27_post, to_slice_mut_back6_post])
          (by rw [s29_post, s25_post, Array.val_to_slice, len_arr]; rfl)
          (by rw [s25_post, s28_post, Array.val_to_slice, Array.val_to_slice, len_arr, len_arr]; simp),
        s25_post, s28_post, bvals_to_slice, bvals_to_slice, hz]
    rw [hgin] at hkey hr
    rw [hjin] at hrej
    rw [hdkp] at m_post
    rw [hek] at ct2_post
    rw [← m_post]
    rcases hG : P.G (abytes m ++ Spec.chunk (abytes dk) (p.dkPkeLen + p.ekLen) 32) with ⟨K', r'⟩
    rw [hG] at hkey hr
    simp only [hG] at hkey hr ⊢
    rw [hr] at ct2_post
    rw [Option.map_some, out_post, ← ct2_post, ← hrej, ← hkey]
    congr 1
    by_cases e : ct = ct2
    · rw [if_pos e, if_neg (by rw [not_not, e])]
    · rw [if_neg e, if_pos (by rwa [Ne, abytes_inj])]
  · rename_i hbf
    step*
    simp only [Option.map_none]
    rw [if_pos (fun h => hbf (hcond.mpr h))]

/-! ## The original ML-KEM-768 refinements -/

theorem kpke_keygen_spec (P : Spec.Prims) (hP : PrimsOK P) (d : Array U8 32#usize) :
    kpke.kpke_keygen 3#usize 1184#usize 1152#usize d ⦃ ek dk =>
      (abytes ek, abytes dk) = Spec.kpkeKeyGen P (abytes d) ⦄ :=
  kpke_keygen_spec_for .mlkem768 P hP d

theorem kpke_encrypt_spec (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 1184#usize)
    (m r : Array U8 32#usize) :
    kpke.kpke_encrypt 3#usize 10#u32 4#u32 1152#usize 1088#usize ek m r ⦃ c =>
      abytes c = Spec.kpkeEncrypt P (abytes ek) (abytes m) (abytes r) ⦄ :=
  kpke_encrypt_spec_for .mlkem768 P hP ek m r

theorem kpke_decrypt_spec (dk : Array U8 1152#usize) (ct : Array U8 1088#usize) :
    kpke.kpke_decrypt 3#usize 10#u32 4#u32 dk ct ⦃ m =>
      abytes m = Spec.kpkeDecrypt (abytes dk) (abytes ct) ⦄ :=
  kpke_decrypt_spec_for .mlkem768 dk ct

@[step] theorem keygen_internal_spec (P : Spec.Prims) (hP : PrimsOK P) (d z : Array U8 32#usize) :
    kpke.keygen_internal d z ⦃ ek dk =>
      (abytes ek, abytes dk) = Spec.keyGenInternal P (abytes d) (abytes z) ⦄ :=
  keygen_internal_spec_for .mlkem768 P hP d z

theorem check_ek_spec (ek : Array U8 1184#usize) :
    kpke.check_ek 3#usize ek ⦃ b => b = true ↔ Spec.ekValid (abytes ek) ⦄ :=
  check_ek_spec_for .mlkem768 ek

@[step] theorem encaps_internal_spec (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 1184#usize)
    (m : Array U8 32#usize) :
    kpke.encaps_internal ek m ⦃ o =>
      o.map (fun (key, ct) => (abytes key, abytes ct)) =
        Spec.encapsInternal P (abytes ek) (abytes m) ⦄ :=
  encaps_internal_spec_for .mlkem768 P hP ek m

@[step] theorem decaps_internal_spec (P : Spec.Prims) (hP : PrimsOK P) (dk : Array U8 2400#usize)
    (ct : Array U8 1088#usize) :
    kpke.decaps_internal dk ct ⦃ o =>
      o.map abytes = Spec.decapsInternal P (abytes dk) (abytes ct) ⦄ :=
  decaps_internal_spec_for .mlkem768 P hP dk ct

end qum
