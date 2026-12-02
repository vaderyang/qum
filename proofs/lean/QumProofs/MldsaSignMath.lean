import QumProofs.MldsaVerifyMath
import QumProofs.MldsaNorm

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Coefficients Canonical toPoly)
open qum.mldsa.sampling (takeMapped matrixPrefix get_set)

private abbrev Matrix := Array (Array Coefficients 7#usize) 8#usize

def maskProduct (a : Matrix) (cols : Nat) (v : PolyVector) (i : Nat) : Fips204.Poly :=
  Fips204.nttInv (productRow a cols v i)

private theorem filled_row (v : PolyVector) (row : Usize) (x : Coefficients)
    (rows : Nat) (hr : rows ≤ 8) (hV : ∀ i < rows, Canonical v.val[i]!) (hx : Canonical x) :
    ∀ i < rows, Canonical (v.set row x).val[i]! := by
  intro i hi
  rw [get_set _ _ _ _ (by scalar_tac)]
  split
  · exact hx
  · exact hV _ hi

private theorem set_at_row (v : PolyVector) (row : Usize) (x : Coefficients)
    (hr : row.val < 8) :
    (v.set row x).val[row.val]! = x := by rw [get_set _ _ _ _ (by simpa using hr),ite_eq_left rfl]

/-- The signing commitment first multiplies the sampled mask by the public
    matrix, then retains both the full result and its high bits. -/
theorem sign_matrix_rows_spec (rows cols : Usize) (g : U32) (a : Matrix) (v w w1 : PolyVector)
    (row : Usize) (hk : rows.val ≤ 8) (hl : cols.val ≤ 7)
    (hg : g = 95232#u32 ∨ g = 261888#u32)
    (ha : ∀ i < rows.val, ∀ j < cols.val, Canonical a.val[i]!.val[j]!)
    (hv : ∀ i < cols.val, Canonical v.val[i]!) (hw : ∀ i < rows.val, Canonical w.val[i]!) :
    sign_iteration_loop0 rows cols g a v w w1 row ⦃ out high =>
      ∀ i < rows.val, Canonical out.val[i]! ∧
        (toPoly out.val[i]! = if i < row.val then toPoly w.val[i]! else maskProduct a cols.val v i) ∧
        (toPoly high.val[i]! = if i < row.val then toPoly w1.val[i]!
          else (maskProduct a cols.val v i).map (Fips204.highBits g.val)) ⦄ := by
  unfold sign_iteration_loop0
  split
  · rename_i hit
    have hRow : row.val < rows.val := hit
    have hr : row.val < 8 := by omega
    step as ⟨aRow,hARow⟩
    have hA : aRow = a.val[row.val]! := by rw [getElem!_pos a.val row.val (by simpa using hr),hARow]
    step as ⟨t,put,_,hPut⟩
    step with matrix_product_row_spec aRow v cols t hl (by rw [hA]; exact ha _ hRow) hv
      as ⟨prod,hProd,hProd'⟩
    step as ⟨elem2,put2,he2,hPut2⟩
    have hElem2 : elem2 = prod := by
      rw [vector_value _ _ hr elem2 he2,hPut,set_at_row _ _ _ hr]
    step with arith.ntt_inv_spec elem2 (hElem2 ▸ hProd) as ⟨adj,hAdj,hAdj'⟩
    step as ⟨elem3,he3⟩
    have hW : put2 adj = w.set row adj := by
      rw [hPut2,hPut,Array.eq_iff,Array.set_val_eq,Array.set_val_eq,Array.set_val_eq,List.set_set]
    have hElem3 : elem3 = adj := by rw [vector_value _ _ hr elem3 he3,hW,set_at_row _ _ _ hr]
    step as ⟨dest,put3,_,hPut3⟩
    step with high_bits_poly_spec elem3 dest g (hElem3 ▸ hAdj) hg as ⟨bits,hBits⟩
    step as ⟨next,hNext⟩
    have hDec := usize_successor_decreases _ _ hNext
    step with sign_matrix_rows_spec rows cols g a v (put2 adj) (put3 bits) next
      hk hl hg ha hv (by rw [hW]; exact filled_row _ _ _ _ hk hw hAdj) as ⟨out,high,hOut⟩
    rename_i i hi
    obtain ⟨hCan,hO,hH⟩ := hOut i hi
    have hi8 : i < 8 := by omega
    refine ⟨hCan, ?_, ?_⟩
    · rw [hO,hNext,hW,get_set _ _ _ _ hi8]
      by_cases he : row.val = i
      · subst i
        simp [hAdj',hElem2,hProd',hA,maskProduct,productRow]
      · simp [he,show i < row.val+1 ↔ i < row.val by omega]
    · rw [hH,hNext,hPut3,get_set _ _ _ _ hi8]
      by_cases he : row.val = i
      · subst i
        simp [hBits,hElem3,hAdj',hElem2,hProd',hA,maskProduct,productRow]
      · simp [he,show i < row.val+1 ↔ i < row.val by omega]
  · rename_i hstop
    simp only [WP.spec_ok]
    intro i hi
    exact ⟨hw i hi,by simp [show i < row.val by scalar_tac]⟩
termination_by Usize.max - row.val
decreasing_by (simp_wf; assumption)

private def responseAt (v : PolyVector) (cs : Coefficients) (row j : Nat) : Nat :=
  Fips204.add (coeffAt v row j) (toPoly cs)[j]!

private theorem add_response_row (q : U32) (v : PolyVector) (row : Usize) (beta bad : U32)
    (cs : Coefficients) (i : Usize) (hRow : row.val < 8)
    (hq : q.val ≤ Fips204.q) (hBeta : beta.val ≤ q.val)
    (hv : Canonical v.val[row.val]!) (hc : Canonical cs) :
    sign_iteration_loop1_loop0 q v row beta bad cs i ⦃ out flag =>
      Canonical out.val[row.val]! ∧
      (∀ j < 8, ∀ k < 256, coeffAt out j k =
        if j = row.val ∧ i.val ≤ k then responseAt v cs j k else coeffAt v j k) ∧
      (flag.val = 0 ↔ bad.val = 0 ∧ ∀ k < 256, i.val ≤ k →
        inBound (q.val-beta.val) (responseAt v cs row.val k)) ⦄ := by
  unfold sign_iteration_loop1_loop0
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hi : i.val < 256 := by scalar_tac
    step as ⟨vRow,hVRow⟩
    have hVRow' : vRow = v.val[row.val]! := vector_value _ _ hRow _ hVRow
    step as ⟨y,hy⟩
    step as ⟨d,hd⟩
    have hy' : y.val < Fips204.q := by rw [hy]; apply arith.canonical_get (hVRow' ▸ hv)
    have hd' : d.val < Fips204.q := by rw [hd]; apply arith.canonical_get hc
    step with arith.add_q_spec y d hy' hd' as ⟨x,hX,hX'⟩
    step as ⟨r,put,hR,hPut⟩
    step as ⟨r1,hR1⟩
    step as ⟨bound,hBound⟩
    step with arith.outside_bound_spec x bound hX' (by omega) as ⟨bad1,hBad1⟩
    step as ⟨nextBad,hNextBad,_⟩
    step as ⟨next,hNext⟩
    have hPut' : put r1 = v.set row (v.val[row.val]!.set i x) := by
      rw [hPut,hR1,vector_value _ _ hRow _ hR]
    have hCan : Canonical (put r1).val[row.val]! := by
      rw [hPut',set_at_row _ _ _ hRow]
      exact arith.canonical_set hv _ _ hX'
    have hX'' : x.val = responseAt v cs row.val i.val := by
      unfold responseAt coeffAt
      rw [hX,← hVRow',arith.poly_get vRow _ (by simpa using hi),arith.poly_get cs _ (by simpa using hi),← hy,← hd]
    have hDec := usize_successor_decreases _ _ hNext
    step with add_response_row q (put r1) row beta nextBad cs next hRow hq hBeta hCan hc
      as ⟨out,flag,ho,hCoeff,hFlag⟩
    refine ⟨ho,?_,?_⟩
    · intro j hj k hk
      rw [hCoeff j hj k hk,hPut',hNext]
      simp only [coeff_set _ _ _ _ _ _ hj hi,responseAt]
      by_cases h : j = row.val
      · subst j
        by_cases he : k = i.val
        · subst k; simp [hX'',responseAt]
        · simp [he,show i.val+1 ≤ k ↔ i.val ≤ k by omega]
      · simp [h]
    · have hFlag' : bad1.val = 0 ↔ inBound (q.val-beta.val) (responseAt v cs row.val i.val) := by
        rw [hBad1,hBound,hX'']
        unfold inBound
        split <;> simp [*]
      rw [hFlag,hNextBad,UScalar.val_or,Nat.or_eq_zero_iff,hFlag',hNext]
      have hr : ∀ k < 256, i.val+1 ≤ k →
          (inBound (q.val-beta.val) (responseAt (put r1) cs row.val k) ↔
            inBound (q.val-beta.val) (responseAt v cs row.val k)) := by
        intro k hk hk'
        rw [hPut',responseAt,responseAt,coeff_set _ _ _ _ _ _ hRow hi]
        simp [show k ≠ i.val by omega]
      constructor
      · rintro ⟨⟨hOld,hThis⟩,hRest⟩
        refine ⟨hOld,fun k hk hK => ?_⟩
        by_cases he : k = i.val
        · simpa [he] using hThis
        · exact (hr k hk (by omega)).mp (hRest k hk (by omega))
      · rintro ⟨hOld,hAll⟩
        exact ⟨⟨hOld,hAll _ hi (by rfl)⟩,fun k hk hk' =>
          (hr k hk hk').mpr (hAll k hk (by omega))⟩
  · rename_i hge
    simp only [arith.N] at hge
    simp only [WP.spec_ok]
    refine ⟨hv,fun j hj k hk => by simp [show ¬i.val ≤ k by scalar_tac],?_⟩
    exact ⟨fun he => ⟨he,fun _ _ _ => by exfalso; scalar_tac⟩,And.left⟩
termination_by Usize.max - i.val
decreasing_by (simp_wf; assumption)

def challengeTimes (c s : Coefficients) : Fips204.Poly :=
  Fips204.nttInv (Fips204.product (toPoly c) (toPoly s))

def signResponse (c : Coefficients) (v s : PolyVector) (i j : Nat) : Nat :=
  Fips204.add (coeffAt v i j) (challengeTimes c s.val[i]!)[j]!

/-- Accumulate each response coefficient and all strict response norm tests. -/
theorem sign_responses_spec (cols : Usize) (q : U32) (s : SecretPolys) (v : PolyVector) (row : Usize)
    (c : Coefficients) (beta bad : U32) (cs : Coefficients)
    (hc : Canonical c) (hCs : Canonical cs) (hCols : cols.val ≤ 7)
    (hq : q.val ≤ Fips204.q) (hb : beta.val ≤ q.val)
    (hs : ∀ i < cols.val, Canonical s.s1.val[i]!) (hv : ∀ i < cols.val, Canonical v.val[i]!) :
    sign_iteration_loop1 cols q s v row c beta bad cs ⦃ same out flag tmp =>
      same = s ∧ Canonical tmp ∧
      (∀ i < cols.val, Canonical out.val[i]! ∧ ∀ j < 256, coeffAt out i j =
        if i < row.val then coeffAt v i j else signResponse c v s.s1 i j) ∧
      (flag.val = 0 ↔ bad.val = 0 ∧ ∀ i < cols.val, row.val ≤ i → ∀ j < 256,
        inBound (q.val-beta.val) (signResponse c v s.s1 i j)) ⦄ := by
  unfold sign_iteration_loop1
  split
  · rename_i hit
    have hrow : row.val < cols.val := hit
    have hr : row.val < 8 := by omega
    step as ⟨poly,hPoly⟩
    have hP : poly = s.s1.val[row.val]! := vector_value _ _ hr _ hPoly
    step with arith.product_spec c poly cs hc (by rw [hP]; exact hs _ hrow) hCs
      as ⟨prod,hProd,hProd'⟩
    step with arith.ntt_inv_spec prod hProd as ⟨adj,hAdj,hAdj'⟩
    have hA : toPoly adj = challengeTimes c s.s1.val[row.val]! := by
      rw [hAdj',hProd',hP,challengeTimes]
    step with add_response_row q v row beta bad adj 0#usize hr hq hb (hv _ hrow) hAdj
      as ⟨mid,f,hM,hCoeff,hFlag⟩
    step as ⟨next,hNext⟩
    have hDec := usize_successor_decreases _ _ hNext
    have hMid : ∀ i < cols.val, Canonical mid.val[i]! := by
      intro i hi
      by_cases he : i = row.val
      · subst i; exact hM
      · apply poly_bound
        intro k hk
        change coeffAt mid i k < Fips204.q
        rw [hCoeff i (by omega) k hk]
        simp only [he,false_and,↓reduceIte,coeffAt]
        rw [arith.poly_get _ _ (by simpa using hk)]
        apply arith.canonical_get (hv _ hi)
    step with sign_responses_spec cols q s mid next c beta f adj hc hAdj hCols hq hb hs hMid
      as ⟨same,out,flag,tmp,hS,hTmp,hOut,hZero⟩
    refine ⟨hS,hTmp,?_,?_⟩
    · intro i hi
      obtain ⟨hCanon,hR⟩ := hOut i hi
      refine ⟨hCanon,fun j hj => ?_⟩
      rw [hR j hj,hNext]
      by_cases he : i = row.val
      · subst i
        simp [hCoeff _ hr _ hj, responseAt,signResponse,hA]
      · have hE : coeffAt mid i j = coeffAt v i j := by
          rw [hCoeff i (by omega) j hj]
          simp [he]
        simp only [signResponse,hE,show i < row.val+1 ↔ i < row.val by omega]
    · rw [hZero,hFlag,hNext]
      have hThis : ∀ j < 256, responseAt v adj row.val j = signResponse c v s.s1 row.val j := by
        intro j hj
        simp [responseAt,signResponse,hA]
      have hRest : ∀ i < cols.val, row.val+1 ≤ i → ∀ j < 256,
          signResponse c mid s.s1 i j = signResponse c v s.s1 i j := by
        intro i hi hi' j hj
        simp only [signResponse,hCoeff i (by omega) j hj,show i ≠ row.val by omega,false_and,↓reduceIte]
      constructor
      · rintro ⟨⟨hBad,hRow⟩,hRows⟩
        refine ⟨hBad,fun i hi hi' j hj => ?_⟩
        by_cases he : i = row.val
        · subst i; simpa [hThis _ hj] using hRow j hj (by simp)
        · simpa [hRest i hi (by omega) j hj] using hRows i hi (by omega) j hj
      · rintro ⟨hBad,hAll⟩
        refine ⟨⟨hBad,fun j hj _ => ?_⟩,fun i hi hi' j hj => ?_⟩
        · rw [hThis _ hj]
          exact hAll _ hrow (by rfl) j hj
        · rw [hRest i hi hi' j hj]
          exact hAll i hi (by omega) j hj
  · rename_i hStop
    simp only [WP.spec_ok]
    refine ⟨rfl,hCs,fun i hi => ⟨hv _ hi,fun j hj => by simp [show i < row.val by scalar_tac]⟩,?_⟩
    exact ⟨fun he => ⟨he,fun _ _ _ _ _ => by exfalso; scalar_tac⟩,And.left⟩
termination_by Usize.max - row.val
decreasing_by (simp_wf; assumption)

private abbrev HintVector := Array (Array U8 256#usize) 8#usize

def hintCoeff (h : HintVector) (row j : Nat) : Nat := (h.val[row]!.val[j]!).val

private def shortResidue (w : PolyVector) (cs : Coefficients) (row j : Nat) : Nat :=
  Fips204.sub (coeffAt w row j) (toPoly cs)[j]!

private def signingHint (g : Nat) (w : PolyVector) (cs ct : Coefficients) (row j : Nat) : Nat :=
  let t := (toPoly ct)[j]!
  Fips204.makeHint g (Fips204.sub 0 t) (Fips204.add (shortResidue w cs row j) t)

private def lowWithin (g beta : Nat) (w : PolyVector) (cs ct : Coefficients) (row j : Nat) : Prop :=
  inBound (g-beta) (Fips204.modQ (Fips204.lowBits g (shortResidue w cs row j))) ∧
    inBound g (toPoly ct)[j]!

private theorem hint_replace (h : HintVector) (row j : Usize) (x : U8) (i k : Nat)
    (hi : i < 8) (hk : k < 256) :
    hintCoeff (h.set row (h.val[row.val]!.set j x)) i k =
      if i = row.val ∧ k = j.val then x.val else hintCoeff h i k := by
  unfold hintCoeff
  rw [get_set _ _ _ _ hi]
  by_cases he : i = row.val
  · subst i
    simp only [ite_true,true_and]
    rw [get_set _ _ _ _ hk]
    by_cases hj : k = j.val <;> simp [hj,eq_comm]
  · simp [he,Ne.symm he]

private theorem hint_row_eval (g : U32) (h : HintVector) (w : PolyVector) (row : Usize)
    (beta bad : U32) (cs ct : Coefficients) (weight j : Usize)
    (hg : g = 95232#u32 ∨ g = 261888#u32) (hG : g.val ≤ Fips204.q) (hb : beta.val ≤ g.val)
    (hr : row.val < 8) (hw : Canonical w.val[row.val]!) (hc : Canonical cs) (ht : Canonical ct)
    (hj : j.val ≤ 256) (hCap : weight.val+(256-j.val) ≤ Usize.max) :
    sign_iteration_loop2_loop0 g h w row beta bad cs ct weight j ⦃ out flag total =>
      (∀ i < 8, ∀ k < 256, hintCoeff out i k =
         if i = row.val ∧ j.val ≤ k then signingHint g.val w cs ct i k else hintCoeff h i k) ∧
      (flag.val = 0 ↔ bad.val = 0 ∧ ∀ k < 256, j.val ≤ k → lowWithin g.val beta.val w cs ct row.val k) ∧
      total.val = weight.val+((List.range' j.val (256-j.val)).map (signingHint g.val w cs ct row.val)).sum ∧
      total.val ≤ weight.val+(256-j.val) ⦄ := by
  unfold sign_iteration_loop2_loop0
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hJ : j.val < 256 := by scalar_tac
    step as ⟨w0,hw0⟩
    have hW : w0 = w.val[row.val]! := vector_value _ _ hr _ hw0
    step as ⟨x,hx⟩
    step as ⟨y,hy⟩
    have hX : x.val < Fips204.q := by rw [hx]; apply arith.canonical_get (hW ▸ hw)
    have hY : y.val < Fips204.q := by rw [hy]; apply arith.canonical_get hc
    step with arith.sub_q_spec x y hX hY as ⟨r,hR,hR'⟩
    have hRval : r.val = shortResidue w cs row.val j.val := by
      unfold shortResidue coeffAt
      rw [hR,← hW,arith.poly_get w0 _ (by simpa using hJ),arith.poly_get cs _ (by simpa using hJ),← hx,← hy]
    step with arith.low_bits_spec r g hR' hg as ⟨low,hLow,hLow'⟩
    step as ⟨bound,hBound⟩
    step with arith.outside_bound_spec low bound hLow' (by omega) as ⟨b1,hB1⟩
    step as ⟨bad1,hBad1,_⟩
    step as ⟨t,hT⟩
    have hT' : t.val < Fips204.q := by rw [hT]; apply arith.canonical_get ht
    have hTval : t.val = (toPoly ct)[j.val]! := by rw [arith.poly_get ct _ (by simpa using hJ),hT]
    step with arith.outside_bound_spec t g hT' hG as ⟨b2,hB2⟩
    step as ⟨bad2,hBad2,_⟩
    step with arith.sub_q_spec 0#u32 t (by decide) hT' as ⟨neg,hNeg,hNeg'⟩
    step with arith.add_q_spec r t hR' hT' as ⟨sum,hSum,hSum'⟩
    step with arith.make_hint_spec neg sum g hSum' hNeg' hg as ⟨xBit,hXBit⟩
    have hBit : xBit.val = signingHint g.val w cs ct row.val j.val := by
      rw [hXBit,signingHint,hNeg,hSum,hRval,hTval]
    have hOne : xBit.val ≤ 1 := by unfold Fips204.makeHint at hXBit; split at hXBit <;> omega
    step as ⟨bits,put,hBits,hPut⟩
    step as ⟨bits1,hBits1⟩
    step as ⟨inc,hInc⟩
    have hInc' : inc.val = xBit.val := by rw [hInc,U8.cast_Usize_val_eq]
    step as ⟨weight1,hWeight1⟩
    step as ⟨next,hNext⟩
    have hDec := usize_successor_decreases _ _ hNext
    have hP : put bits1 = h.set row (h.val[row.val]!.set j xBit) := by
      rw [hPut,hBits1,getElem!_pos h.val row.val (by simpa using hr),hBits]
    step with hint_row_eval g (put bits1) w row beta bad2 cs ct weight1 next hg hG hb hr hw hc ht
      (by omega) (by omega) as ⟨out,flag,total,hHint,hFlag,hTotal,hCap'⟩
    refine ⟨?_,?_,?_,by omega⟩
    · intro i hi k hk
      rw [hHint i hi k hk,hNext,hP,hint_replace _ _ _ _ _ _ hi hk]
      by_cases he : i = row.val
      · subst i
        by_cases hK : k = j.val
        · subst k; simp [hBit]
        · simp [hK,show j.val+1 ≤ k ↔ j.val ≤ k by omega]
      · simp [he]
    · have hThis : b1.val = 0 ∧ b2.val = 0 ↔ lowWithin g.val beta.val w cs ct row.val j.val := by
        rw [hB1,hB2,hBound,hLow,hRval,hTval]
        unfold lowWithin inBound
        split <;> split <;> simp_all
      rw [hFlag,hBad2,UScalar.val_or,Nat.or_eq_zero_iff,hBad1,UScalar.val_or,Nat.or_eq_zero_iff,hNext]
      constructor
      · rintro ⟨⟨⟨hOld,h1⟩,h2⟩,hRest⟩
        refine ⟨hOld,fun k hk hK => ?_⟩
        by_cases he : k = j.val
        · subst k; exact hThis.mp ⟨h1,h2⟩
        · exact hRest k hk (by omega)
      · rintro ⟨hOld,hAll⟩
        obtain ⟨h1,h2⟩ := hThis.mpr (hAll _ hJ (by rfl))
        exact ⟨⟨⟨hOld,h1⟩,h2⟩,fun k hk hK => hAll k hk (by omega)⟩
    · rw [hTotal,hWeight1,hInc',hBit,hNext,show 256-j.val = (256-(j.val+1))+1 by omega,
        List.range'_succ,List.map_cons,List.sum_cons,Nat.add_assoc]
  · rename_i hStop
    simp only [arith.N] at hStop
    have hDone : j.val = 256 := by scalar_tac
    simp only [WP.spec_ok,hDone,Nat.sub_self,List.range'_zero,List.map_nil,List.sum_nil,Nat.add_zero]
    refine ⟨?_,⟨fun he => ⟨he,fun _ hk hk' => by omega⟩,And.left⟩,rfl,Nat.le_refl _⟩
    intro i hi k hk
    simp [show ¬256 ≤ k by omega]
termination_by Usize.max - j.val
decreasing_by (simp_wf; assumption)

def hintAt (g : Nat) (c : Coefficients) (s : SecretPolys) (w : PolyVector)
    (i j : Nat) : Nat :=
  let r := Fips204.sub (coeffAt w i j) (challengeTimes c s.s2.val[i]!)[j]!
  let t := (challengeTimes c s.t0.val[i]!)[j]!
  Fips204.makeHint g (Fips204.sub 0 t) (Fips204.add r t)

def hintWithin (g beta : Nat) (c : Coefficients) (s : SecretPolys) (w : PolyVector)
    (i j : Nat) : Prop :=
  let r := Fips204.sub (coeffAt w i j) (challengeTimes c s.s2.val[i]!)[j]!
  inBound (g-beta) (Fips204.modQ (Fips204.lowBits g r)) ∧
    inBound g (challengeTimes c s.t0.val[i]!)[j]!

def rowWeight (g : Nat) (c : Coefficients) (s : SecretPolys) (w : PolyVector) (i : Nat) : Nat :=
  ((List.range' 0 256).map (hintAt g c s w i)).sum

/-- The hint loop computes both remaining norm tests and counts all set bits
    before the signing attempt releases its decision. -/
theorem sign_hints_spec (rows : Usize) (g : U32) (s : SecretPolys) (h : HintVector)
    (w : PolyVector) (row : Usize) (c : Coefficients) (beta bad : U32)
    (cs ct : Coefficients) (weight : Usize) (hk : rows.val ≤ 8) (hr : row.val ≤ rows.val)
    (hg : g = 95232#u32 ∨ g = 261888#u32) (hG : g.val ≤ Fips204.q) (hb : beta.val ≤ g.val)
    (hc : Canonical c) (hcs : Canonical cs) (hct : Canonical ct) (hw : ∀ i < rows.val, Canonical w.val[i]!)
    (hs : ∀ i < rows.val, Canonical s.s2.val[i]!) (ht : ∀ i < rows.val, Canonical s.t0.val[i]!)
    (hCap : weight.val ≤ 256*row.val) :
    sign_iteration_loop2 rows g s h w row c beta bad cs ct weight ⦃ out flag _ _ total =>
      (∀ i < rows.val, ∀ j < 256, hintCoeff out i j =
        if i < row.val then hintCoeff h i j else hintAt g.val c s w i j) ∧
      (flag.val = 0 ↔ bad.val = 0 ∧
        ∀ i < rows.val, row.val ≤ i → ∀ j < 256, hintWithin g.val beta.val c s w i j) ∧
      total.val = weight.val+((List.range' row.val (rows.val-row.val)).map (rowWeight g.val c s w)).sum ⦄ := by
  unfold sign_iteration_loop2
  split
  · rename_i hit
    have hRow : row.val < rows.val := hit
    have hR : row.val < 8 := by omega
    step as ⟨x,hX⟩
    have hX' := vector_value _ _ hR x hX
    step with arith.product_spec c x cs hc (hX' ▸ hs _ hRow) hcs as ⟨p1,hP1,hP1'⟩
    step with arith.ntt_inv_spec p1 hP1 as ⟨v,hV,hV'⟩
    have hv : toPoly v = challengeTimes c s.s2.val[row.val]! := by
      rw [hV',hP1',hX',challengeTimes]
    step as ⟨y,hY⟩
    have hY' := vector_value _ _ hR y hY
    step with arith.product_spec c y ct hc (hY' ▸ ht _ hRow) hct as ⟨p2,hP2,hP2'⟩
    step with arith.ntt_inv_spec p2 hP2 as ⟨t,hT,hT'⟩
    have ht0 : toPoly t = challengeTimes c s.t0.val[row.val]! := by
      rw [hT',hP2',hY',challengeTimes]
    have hThis (j : Nat) : signingHint g.val w v t row.val j = hintAt g.val c s w row.val j := by
      simp [signingHint,shortResidue,hintAt,hv,ht0]
    have hEnough (j : Nat) : lowWithin g.val beta.val w v t row.val j ↔
        hintWithin g.val beta.val c s w row.val j := by
      simp [lowWithin,shortResidue,hintWithin,hv,ht0]
    have hRoom : weight.val+(256-(0#usize).val) ≤ Usize.max := by
      have hMax : 2048 ≤ Usize.max := by scalar_tac
      change weight.val+256 ≤ Usize.max
      omega
    step with hint_row_eval g h w row beta bad v t weight 0#usize hg hG hb hR (hw _ hRow) hV hT
      (by decide) hRoom as ⟨mid,flag,weight1,hMid,hFlag,hWeight,hMax⟩
    step as ⟨next,hNext⟩
    have hDec := usize_successor_decreases _ _ hNext
    have hCap' : weight1.val ≤ 256*next.val := by
      change weight1.val ≤ weight.val+256 at hMax
      omega
    step with sign_hints_spec rows g s mid w next c beta flag v t weight1 hk (by omega)
      hg hG hb hc hV hT hw hs ht hCap' as ⟨out,flag',_,_,total,hOut,hFlag',hTotal⟩
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj
      rw [hOut i hi j hj,hNext,hMid i (by omega) j hj]
      by_cases he : i = row.val
      · subst i
        simp [hThis]
      · simp [he,show i < row.val+1 ↔ i < row.val by omega]
    · rw [hFlag',hFlag,hNext]
      simp only [show (0#usize).val = 0 by rfl,Nat.zero_le,forall_const,hEnough]
      constructor
      · rintro ⟨⟨hBad,hThis⟩,hRest⟩
        refine ⟨hBad,fun i hi hi' j hj => ?_⟩
        by_cases he : i = row.val
        · subst i; exact hThis j hj
        · exact hRest i hi (by omega) j hj
      · rintro ⟨hBad,hAll⟩
        exact ⟨⟨hBad,fun j hj => hAll _ hRow (by rfl) j hj⟩,fun i hi hi' j hj => hAll i hi (by omega) j hj⟩
    · have hRange : List.range' row.val (rows.val-row.val) =
          row.val :: List.range' (row.val+1) (rows.val-(row.val+1)) := by
        conv_lhs => rw [show rows.val-row.val = (rows.val-(row.val+1))+1 by omega,List.range'_succ]
      have hWeight' : weight1.val = weight.val+rowWeight g.val c s w row.val := by
        have he := funext hThis
        unfold rowWeight
        rw [hWeight,Nat.sub_zero,he]
      rw [hTotal,hWeight',hNext,hRange,List.map_cons,List.sum_cons,Nat.add_assoc]
  · rename_i hStop
    have hDone : row.val = rows.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj; simp [show i < row.val by omega]
    · exact ⟨fun hz => ⟨hz,fun _ hi hi' => by omega⟩,And.left⟩
    · simp [hDone]
termination_by Usize.max - row.val
decreasing_by (simp_wf; assumption)

end qum.mldsa
