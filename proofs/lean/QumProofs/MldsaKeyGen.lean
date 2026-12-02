import QumProofs.MldsaBounds
import QumProofs.MldsaKeyCodec
import QumProofs.MldsaProduct

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Coefficients Canonical toPoly)
open qum.mldsa.sampling (takeMapped matrixPrefix)

private abbrev Matrix := Array (Array Coefficients 7#usize) 8#usize

@[step] theorem wipe_dsa_poly_result (p : Coefficients) :
    primitives.wipe_dsa_poly p ⦃ _ => True ⦄ := by simp [primitives.wipe_dsa_poly]

private theorem wipe_vector_loop_result (v : PolyVector) (i : Usize) :
    wipe_vector_loop v i ⦃ _ => True ⦄ := by
  unfold wipe_vector_loop
  split
  · rename_i h
    simp only [MAX_K] at h
    step*
  · simp
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

@[step] theorem wipe_vector_result (v : PolyVector) : wipe_vector v ⦃ _ => True ⦄ :=
  wipe_vector_loop_result v 0#usize

@[step] theorem wipe_secret_polys_result (s : SecretPolys) : wipe_secret_polys s ⦃ _ => True ⦄ := by
  unfold wipe_secret_polys
  step*

private def roundedAt (t s : Fips204.Poly) (j : Nat) : Nat × Nat :=
  let r := Fips204.power2Round (Fips204.add t[j]! s[j]!)
  (Fips204.modQ r.2, r.1)

def coeffAt (a : PolyVector) (i j : Nat) : Nat :=
  (toPoly a.val[i]!)[j]!

theorem coeff_set (v : PolyVector) (r i : Usize) (x : U32) (j k : Nat) (hj : j < 8)
    (hi : i.val < 256) :
    coeffAt (v.set r (v.val[r.val]!.set i x)) j k =
      if j = r.val ∧ k = i.val then x.val else coeffAt v j k := by
  unfold coeffAt
  rw [Array.set_val_eq, getElem!_pos _ j (by simpa using hj)]
  by_cases h : j = r.val
  · subst j
    rw [List.getElem_set_self, arith.poly_set]
    by_cases hk : k = i.val
    · subst k
      rw [_root_.Array.getElem!_set!_self _ _ _ (by simpa)]
      simp
    · rw [_root_.Array.getElem!_set!_ne _ _ _ _ (Ne.symm hk)]
      simp [hk]
  · rw [List.getElem_set_ne (Ne.symm h)]
    simp [h, getElem!_pos v.val j (by simpa using hj)]

private theorem round_row (s2 t0 t1 : PolyVector) (row : Usize) (t : Coefficients) (i : Usize)
    (hr : row.val < 8) (ht : Canonical t) (hs : Canonical s2.val[row.val]!) :
    keygen_internal_loop0_loop0 s2 t0 t1 row t i ⦃ low high => ∀ j < 8, ∀ k < 256,
      (coeffAt low j k, coeffAt high j k) =
        if j = row.val ∧ i.val ≤ k then roundedAt (toPoly t) (toPoly s2.val[j]!) k
        else (coeffAt t0 j k, coeffAt t1 j k) ⦄ := by
  unfold keygen_internal_loop0_loop0
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hi : i.val < 256 := by scalar_tac
    step as ⟨x,hX⟩
    step as ⟨s,hS⟩
    have hS' : s = s2.val[row.val]! := vector_value s2 row hr s hS
    step as ⟨y,hY⟩
    have hx : x.val < Fips204.q := by rw [hX]; apply arith.canonical_get ht
    have hy : y.val < Fips204.q := by rw [hY]; apply arith.canonical_get (hS' ▸ hs)
    step with arith.add_q_spec x y hx hy as ⟨a,ha,hA⟩
    step with arith.power2round_spec a hA as ⟨hiVal,loVal,hHi,hLo,_⟩
    step as ⟨hiRow,hiPut,hHiRow,hHiPut⟩
    step as ⟨hiRow',hHiRow'⟩
    step as ⟨loRow,loPut,hLoRow,hLoPut⟩
    step as ⟨loRow',hLoRow'⟩
    step as ⟨next,hNext⟩
    have hH : hiPut hiRow' = t1.set row (t1.val[row.val]!.set i hiVal) := by
      rw [hHiPut,hHiRow', vector_value t1 row hr hiRow hHiRow]
    have hL : loPut loRow' = t0.set row (t0.val[row.val]!.set i loVal) := by
      rw [hLoPut,hLoRow', vector_value t0 row hr loRow hLoRow]
    have hRound : (loVal.val,hiVal.val) = roundedAt (toPoly t) (toPoly s2.val[row.val]!) i.val := by
      rw [hLo,hHi,ha,roundedAt,arith.poly_get,arith.poly_get,hX,hY,hS']
    step with round_row s2 (loPut loRow') (hiPut hiRow') row t next hr ht hs
      as ⟨low,high,hFinal⟩
    rename_i j hj k hk
    rw [hFinal j hj k hk,hNext,hH,hL,coeff_set _ _ _ _ _ _ hj hi,coeff_set _ _ _ _ _ _ hj hi]
    by_cases h : j = row.val
    · subst j
      by_cases he : k = i.val
      · subst k
        simpa using hRound
      · have hh : i.val+1 ≤ k ↔ i.val ≤ k := by omega
        simp [he,hh]
    · simp [h]
  · rename_i hstop
    simp only [arith.N] at hstop
    simp only [WP.spec_ok]
    intro j hj k hk
    simp [show ¬i.val ≤ k by scalar_tac]
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

def productRow (a : Matrix) (cols : Nat) (v : PolyVector) (j : Nat) : Fips204.Poly :=
  (List.range cols).foldl (rowStep a.val[j]! v) Fips204.zeroPoly

private def roundedMatrix (a : Matrix) (cols : Nat) (v s : PolyVector) (j k : Nat) : Nat × Nat :=
  roundedAt (Fips204.nttInv (productRow a cols v j)) (toPoly s.val[j]!) k

private theorem round_rows (rows cols : Usize) (a : Matrix) (s2 t0 v t1 : PolyVector)
    (row : Usize) (t : Coefficients) (hr : rows.val ≤ 8) (hc : cols.val ≤ 7)
    (ha : ∀ i < rows.val, ∀ j < cols.val, Canonical a.val[i]!.val[j]!)
    (hs : ∀ i < rows.val, Canonical s2.val[i]!) (hv : ∀ j < cols.val, Canonical v.val[j]!) :
    keygen_internal_loop0 rows cols a s2 t0 v t1 row t ⦃ low high _ => ∀ j < rows.val, ∀ k < 256,
      (coeffAt low j k, coeffAt high j k) =
        if j < row.val then (coeffAt t0 j k, coeffAt t1 j k)
        else roundedMatrix a cols.val v s2 j k ⦄ := by
  unfold keygen_internal_loop0
  split
  · rename_i hlt
    have hrow : row.val < rows.val := hlt
    have hRow : row.val < a.val.length := by simp; omega
    step as ⟨aRow,hA⟩
    have hA' : aRow = a.val[row.val]! := by rw [hA,getElem!_pos a.val row.val hRow]
    step with matrix_product_row_spec aRow v cols t hc (by rw [hA']; exact ha _ hrow) hv
      as ⟨prod,hP,hProd⟩
    step with arith.ntt_inv_spec prod hP as ⟨adj,hAdj,hAdj'⟩
    step with round_row s2 t0 t1 row adj 0#usize (by omega) hAdj (hs _ hrow)
      as ⟨lo,hi,hRow'⟩
    step as ⟨next,hNext⟩
    step with round_rows rows cols a s2 lo v hi next adj hr hc ha hs hv as ⟨low,high,_,hFinal⟩
    rename_i j hj k hk
    rw [hFinal j hj k hk,hNext]
    by_cases h : j = row.val
    · subst j
      rw [ite_eq_right (by omega : ¬row.val < row.val), ite_eq_left (by omega : row.val < row.val+1),
        hRow' _ (by omega) _ hk]
      simp [roundedMatrix, hAdj', hProd, hA',productRow]
    · have he : j < row.val+1 ↔ j < row.val := by omega
      simp only [he]
      rw [hRow' _ (by omega) _ hk]
      simp [h]
  · rename_i hstop
    simp only [WP.spec_ok]
    intro j hj k hk
    simp [show j < row.val by scalar_tac]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

theorem vector_size {α β : Type} {n : Usize} (f : α → β) (a : Array α n) (count : Nat)
    (hn : count ≤ n.val) : (takeMapped f a count).toArray.size = count := by
  simp [takeMapped, Nat.min_eq_left hn]

theorem vector_get {α β : Type} [Inhabited α] [Inhabited β] {n : Usize}
    (f : α → β) (a : Array α n) (count i : Nat) (hi : i < count) (hn : count ≤ n.val) :
    ((takeMapped f a count).toArray)[i]! = f a.val[i]! := by
  have hb : i < (takeMapped f a count).toArray.size := by rwa [vector_size f a count hn]
  rw [getElem!_pos (takeMapped f a count).toArray i hb, List.getElem_toArray,
    ← getElem!_pos (takeMapped f a count) i (by simpa using hb),
    get_takeMapped _ _ _ _ hi hn]

theorem map_get {α β : Type} [Inhabited α] [Inhabited β]
    (f : α → β) (a : _root_.Array α) (i : Nat) (h : i < a.size) :
    (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.map f) i (by simpa using h), _root_.Array.getElem_map, getElem!_pos a i h]

theorem array_eq_at {α : Type} [Inhabited α] (a b : _root_.Array α)
    (h : a.size = b.size) (hv : ∀ i < a.size, a[i]! = b[i]!) : a = b := by
  apply _root_.Array.ext h
  intro i ha hb
  rw [← getElem!_pos a i ha, ← getElem!_pos b i hb, hv i ha]

theorem vector_ntt_view (v out : PolyVector) (cols : Nat) (hc : cols ≤ 8)
    (h : ∀ j < cols, toPoly out.val[j]! = Fips204.ntt (toPoly v.val[j]!)) :
    (takeMapped toPoly out cols).toArray = (takeMapped toPoly v cols).toArray.map Fips204.ntt := by
  apply array_eq_at
  · rw [_root_.Array.size_map, vector_size _ _ _ hc, vector_size _ _ _ hc]
  · intro j hj
    rw [vector_size _ _ _ hc] at hj
    rw [vector_get toPoly out _ _ hj hc, map_get _ _ _ (by rwa [vector_size toPoly v _ hc]),
      vector_get toPoly v _ _ hj hc, h _ hj]

theorem productRow_eq (a : Matrix) (rows cols : Nat) (v : PolyVector) (i : Nat)
    (hr : rows ≤ 8) (hc : cols ≤ 7) (hi : i < rows) :
    productRow a cols v i =
      (Fips204.matrixProduct (matrixPrefix a cols rows).toArray (takeMapped toPoly v cols).toArray)[i]! := by
  unfold Fips204.matrixProduct productRow
  have hcols : cols ≤ 8 := by omega
  change _ = (((matrixPrefix a cols rows).toArray).map _)[i]!
  rw [map_get _ _ _ (by rwa [matrixPrefix, vector_size _ _ _ hr])]
  have hRow : ((matrixPrefix a cols rows).toArray)[i]! = (takeMapped toPoly a.val[i]! cols).toArray := by
    exact vector_get _ _ _ _ hi hr
  rw [hRow, vector_size _ _ _ hcols]
  apply keccak.fold_congr_mem
  intro j hj acc
  have hj' : j < cols := by simpa using hj
  rw [rowStep, vector_get toPoly a.val[i]! _ _ hj' hc, vector_get toPoly v _ _ hj' hcols]

private def specRounded (p : Fips204.Params) (a : Fips204.Matrix) (s1Hat s2 : Fips204.Vector) :
    _root_.Array (_root_.Array (Nat × Int)) :=
  let tHat := Fips204.matrixProduct a s1Hat
  let t := (List.range p.k).toArray.map fun i => Fips204.map₂ Fips204.add (Fips204.nttInv tHat[i]!) s2[i]!
  t.map (Array.map Fips204.power2Round)

theorem range_get (n i : Nat) (hi : i < n) : (List.range n).toArray[i]! = i := by
  rw [getElem!_pos (List.range n).toArray i (by simpa using hi), List.getElem_toArray, List.getElem_range]

private theorem specRounded_get (p : Fips204.Params) (a : Matrix) (v s : PolyVector)
    (hk : p.k ≤ 8) (hl : p.l ≤ 7) (i j : Nat) (hi : i < p.k) (hj : j < 256) :
    let rounded := ((specRounded p (matrixPrefix a p.l p.k).toArray (takeMapped toPoly v p.l).toArray
       (takeMapped toPoly s p.k).toArray)[i]!)[j]!
    roundedMatrix a p.l v s i j = (Fips204.modQ rounded.2, rounded.1) := by
  let tHat := Fips204.matrixProduct (matrixPrefix a p.l p.k).toArray (takeMapped toPoly v p.l).toArray
  let row := fun (k : Nat) => Fips204.map₂ Fips204.add (Fips204.nttInv tHat[k]!) (takeMapped toPoly s p.k).toArray[k]!
  let t := (List.range p.k).toArray.map row
  have hTi : i < t.size := by simpa [t] using hi
  have hAt : t[i]! = row i := by
    unfold t
    rw [map_get _ _ _ (by simpa using hi), range_get _ _ hi]
  have hTj : j < (t[i]!).size := by simpa [hAt,row,Fips204.map₂,Fips204.n] using hj
  change roundedMatrix a p.l v s i j =
    (Fips204.modQ ((t.map (Array.map Fips204.power2Round))[i]!)[j]!.2,
      ((t.map (Array.map Fips204.power2Round))[i]!)[j]!.1)
  rw [map_get _ t i hTi, map_get Fips204.power2Round (t[i]!) j hTj, hAt]
  dsimp only [row,tHat]
  rw [vector_get toPoly s _ _ hi hk, ← productRow_eq _ _ _ _ _ hk hl hi]
  unfold Fips204.map₂ roundedMatrix roundedAt
  rw [map_get _ _ _ (by simpa [Fips204.n] using hj), range_get Fips204.n j hj]

private theorem rounded_views (p : Fips204.Params) (a : Matrix) (v s low high : PolyVector)
    (hk : p.k ≤ 8) (hl : p.l ≤ 7)
    (h : ∀ i < p.k, ∀ j < 256,
      (coeffAt low i j, coeffAt high i j) = roundedMatrix a p.l v s i j) :
    let r := specRounded p (matrixPrefix a p.l p.k).toArray (takeMapped toPoly v p.l).toArray
       (takeMapped toPoly s p.k).toArray
    (takeMapped toPoly low p.k).toArray = r.map (Array.map (Fips204.modQ ∘ Prod.snd)) ∧
    (takeMapped toPoly high p.k).toArray = r.map (Array.map Prod.fst) := by
  dsimp only
  let r := specRounded p (matrixPrefix a p.l p.k).toArray (takeMapped toPoly v p.l).toArray
    (takeMapped toPoly s p.k).toArray
  have hrs : r.size = p.k := by simp [r,specRounded]
  have hrPoly (i : Nat) (hi : i < p.k) : (r[i]!).size = 256 := by
    dsimp only [r,specRounded]
    rw [map_get _ _ _ (by simpa using hi), map_get _ _ _ (by simpa using hi)]
    simp [Fips204.map₂,Fips204.n]
  have view (out : PolyVector) (f : Nat × Int → Nat)
      (he : ∀ i < p.k, ∀ j < 256, coeffAt out i j = f ((r[i]!)[j]!)) :
      (takeMapped toPoly out p.k).toArray = r.map (Array.map f) := by
    apply array_eq_at
    · rw [_root_.Array.size_map, hrs, vector_size toPoly out _ hk]
    · intro i hi
      rw [vector_size toPoly out _ hk] at hi
      rw [vector_get toPoly out _ _ hi hk, map_get _ _ _ (by rwa [hrs])]
      apply array_eq_at
      · simp [hrPoly i hi]
      · intro j hj
        have hj' : j < 256 := by simpa [toPoly] using hj
        rw [map_get _ _ _ (by simpa [hrPoly i hi] using hj')]
        exact he i hi j hj'
  constructor
  · apply view
    intro i hi j hj
    exact congrArg Prod.fst ((h i hi j hj).trans (specRounded_get p a v s hk hl i j hi hj))
  · apply view
    intro i hi j hj
    exact congrArg Prod.snd ((h i hi j hj).trans (specRounded_get p a v s hk hl i j hi hj))

private theorem rounded_bounds (p : Fips204.Params) (a : Matrix) (v s low high : PolyVector)
    (h : ∀ i < p.k, ∀ j < 256,
      (coeffAt low i j, coeffAt high i j) = roundedMatrix a p.l v s i j) :
    FitsCoefficients low p.k 13 4096 ∧ ∀ i < p.k, ∀ x ∈ high.val[i]!.val, x.val < 1024 := by
  have hfit (i j : Nat) (hi : i < p.k) (hj : j < 256) :
      coeffAt high i j < 1024 ∧ coeffAt low i j < Fips204.q ∧
        0 ≤ 4096 - Fips204.centeredMod Fips204.q (coeffAt low i j) ∧
        4096 - Fips204.centeredMod Fips204.q (coeffAt low i j) < 8192 := by
    have he := h i hi j hj
    unfold roundedMatrix roundedAt at he
    obtain ⟨hL,hH⟩ := Prod.mk.inj he
    rw [hL,hH]
    exact Fips204.power2Round_fit _ (Nat.mod_lt _ (by decide))
  have indexOf (poly : Coefficients) (x : U32) (hx : x ∈ poly.val) :
      ∃ i < 256, (toPoly poly)[i]! = x.val := by
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hx
    exact ⟨i, by simpa using hi, by rw [arith.poly_get _ _ hi,he]⟩
  constructor
  · intro i hi
    constructor
    · intro x hx
      obtain ⟨j,hj,hv⟩ := indexOf _ _ hx
      exact hv ▸ (hfit i j hi hj).2.1
    · intro x hx
      obtain ⟨j,hj,hv⟩ := indexOf _ _ hx
      have hh := (hfit i j hi hj).2.2
      unfold coeffAt at hh
      rw [hv] at hh
      exact hh
  · intro i hi x hx
    obtain ⟨j,hj,hv⟩ := indexOf _ _ hx
    exact hv ▸ (hfit i j hi hj).1

private theorem array_bytes_set {n : Usize} (a : Array U8 n) (i : Usize) (b : U8) :
    abytes (a.set i b) = (abytes a).set i.val b.val := by simp [abytes,Array.set_val_eq,List.map_set]

private theorem seed_copied (xi : Array U8 32#usize) (dst src out : Slice U8)
    (a : Array U8 34#usize) (back : Slice U8 → Array U8 34#usize)
    (ha : a = Array.repeat 34#usize 0#u8) (hDst : dst.val = a.val) (hBack : back = a.from_slice)
    (hs : src = xi.to_slice) (hCopy : out.val = dst.val.setSlice! 0 src.val) :
    abytes (back out) = abytes xi ++ [0,0] := by
  have h := copy_into a dst out src 0 hDst hCopy
  rw [hBack,abytes_from_slice _ _ h.2,h.1,hs,bvals_to_slice,ha,abytes_repeat,
    setSlice_eq _ _ _ (by simp [abytes_length])]
  simp [abytes_length]

private theorem prefix_bytes {n : Usize} (a : Array U8 n) (s : Slice U8) (i : Nat)
    (h : s.val = a.val.slice 0 i) : bvals s = (abytes a).take i := by
  simpa [Spec.chunk] using bvals_slice a s 0 i h

private theorem expand_shake_array {n : Usize} (input before after : Slice U8) (a : Array U8 n)
    (back : Slice U8 → Array U8 n) (ha : before.val = a.val) (hb : back = a.from_slice)
    (h1 : after.length = before.length) (h2 : bvals after = Fips202.shake256 (bvals input) before.length) :
    abytes (back after) = Fips202.shake256 (bvals input) n.val := by
  have h := show before.length = n.val by rw [Slice.length,ha,Array.length_eq]
  rw [hb, abytes_from_slice _ _ (h1.trans h),h2,h]

private theorem fits_small (v : PolyVector) (rows width eta : Nat) (hcap : 2*eta < 2^width)
    (h : ∀ i < rows, ∀ x ∈ v.val[i]!.val, x.val < Fips204.q ∧
      -(eta : Int) ≤ Fips204.centeredMod Fips204.q x.val ∧ Fips204.centeredMod Fips204.q x.val ≤ (eta : Int)) :
    FitsCoefficients v rows width eta := by
  intro i hi
  constructor
  · intro x hx
    exact (h i hi x hx).1
  · intro x hx
    have hh := (h i hi x hx).2
    omega

/-- With correctly sized output buffers Algorithm 6 returns the specified key
    pair, or reports an exhausted sampler while preserving both buffers. -/
theorem keygen_internal_spec (set : ParameterSet) (xi : Array U8 32#usize) (pk sk : Slice U8)
    (hpk : pk.length = set.toFips204.params.pkLen) (hsk : sk.length = set.toFips204.params.skLen) :
    keygen_internal set xi pk sk ⦃ status outPk outSk =>
      match Fips204.keyGenInternal set.toFips204 (abytes xi) with
      | some (ek,dk) => status = .Ok () ∧ bvals outPk = ek ∧ bvals outSk = dk
      | none => status = .Err .SamplingLimit ∧ outPk = pk ∧ outSk = sk ⦄ := by
  let ref := set.toFips204.params
  have hk : ref.k ≤ 8 := by cases set <;> decide
  have hl : ref.l ≤ 7 := by cases set <;> decide
  have heta : ref.eta = 2 ∨ ref.eta = 4 := by cases set <;> decide
  have hW : 1 ≤ ref.etaWidth ∧ ref.etaWidth ≤ 20 := by cases set <;> decide
  have hCap : 2*ref.eta < 2^ref.etaWidth := by cases set <;> decide
  unfold keygen_internal
  dsimp only
  step as ⟨pkLen,hPKLen⟩
  have hkL : pk.len = pkLen := by scalar_tac
  simp [hkL]
  step as ⟨skLen,hSKLen⟩
  have hsL : sk.val.length = skLen.val := hsk.trans hSKLen.symm
  rw [ite_eq_left hsL]
  step as ⟨p,hp⟩
  have hK : p.k.val = ref.k := hp.1
  have hL : p.l.val = ref.l := hp.2.1
  have hEta : p.eta.val = ref.eta := hp.2.2.1
  have hWidth : p.eta_width.val = ref.etaWidth := hp.2.2.2.2.2.2.2.2.1
  have hK' : p.k.val ≤ 8 := by omega
  have hL' : p.l.val ≤ 7 := by omega
  let data := Array.repeat 34#usize 0#u8
  step as ⟨dst,back,hDst,hBack⟩
  step as ⟨seed,hSeed⟩
  step as ⟨copied,hCopy⟩
  have hInput := seed_copied xi dst seed copied data back rfl hDst hBack hSeed hCopy
  step as ⟨k,hk'⟩
  step as ⟨input,hInput'⟩
  step as ⟨l,hl'⟩
  step as ⟨input',hInput''⟩
  have hk8 : k.val = ref.k := by rw [hk',← hK]; scalar_tac
  have hl8 : l.val = ref.l := by rw [hl',← hL]; scalar_tac
  have hInputBytes : abytes input' = abytes xi ++ [ref.k,ref.l] := by
    rw [hInput'',array_bytes_set,hInput',array_bytes_set,hInput,
      List.set_append_right _ _ (by simp [abytes_length]),
      List.set_append_right _ _ (by simp [abytes_length])]
    simp [abytes_length,hk8,hl8]
  step as ⟨src,hSrc⟩
  step as ⟨output,put,hOutput,hPut⟩
  step with keccak.shake256_spec src output as ⟨expanded,hExp,hBytes⟩
  let seeds := Fips202.shake256 (abytes xi ++ [ref.k,ref.l]) 128
  have hExp' : abytes (put expanded) = seeds := by
    rw [expand_shake_array src output expanded _ put hOutput hPut hExp hBytes,
      hSrc,bvals_to_slice,hInputBytes]
    rfl
  step
  step
  step as ⟨rho,hRho,hRhoLen⟩
  have hRhoBytes : bvals rho = seeds.take 32 := by
    rw [prefix_bytes (put expanded) rho 32 (by simpa only [Array.val_to_slice] using hRho), hExp']
  have hr : rho.length = 32 := by scalar_tac
  step with sampling.expand_a_spec p ref hp rho _ hr hk hl as ⟨aOk,a,hA⟩
  let refA := (matrixPrefix a ref.l ref.k).toArray
  cases aOk
  · have hNone : Fips204.expandA ref (seeds.take 32) = none := by simpa [hRhoBytes] using hA.symm
    simp only [Bool.false_eq_true,↓reduceIte]
    step
    step
    simp [Fips204.keyGenInternal,abytes_length,ref,seeds,hNone]
  · have hSome : Fips204.expandA ref (seeds.take 32) = some refA := by
      simpa [hRhoBytes,hK,hL,refA] using hA.symm
    have hA' : ∀ i < p.k.val, ∀ j < p.l.val, Canonical a.val[i]!.val[j]! := by
      simpa only [hK,hL] using sampled_matrix_canonical ref _ a hk hl hSome
    simp only [↓reduceIte]
    step as ⟨seedS,hSeedS,hSeedLen⟩
    have hSeedSBytes : bvals seedS = Fips204.block seeds 32 64 := by
      simpa [Fips204.block,Spec.chunk,hExp'] using
        bvals_slice (put expanded) seedS 32 96 (by simpa only [Array.val_to_slice] using hSeedS)
    have hSeedSLen : seedS.length = 64 := by scalar_tac
    step with sampling.expand_s_spec p ref hp seedS _ _ hSeedSLen hk hl heta as ⟨sOk,s1,s2,hS⟩
    let refS1 := (takeMapped toPoly s1 ref.l).toArray
    let refS2 := (takeMapped toPoly s2 ref.k).toArray
    cases sOk
    · have hNone : Fips204.expandS ref (Fips204.block seeds 32 64) = none := by
        simpa [hSeedSBytes] using hS.symm
      simp only [Bool.false_eq_true,↓reduceIte]
      step
      step
      step
      simp [Fips204.keyGenInternal,abytes_length,ref,seeds,hSome,hNone]
    · have hS' : Fips204.expandS ref (Fips204.block seeds 32 64) = some (refS1,refS2) := by
        simpa [hSeedSBytes,hK,hL,refS1,refS2] using hS.symm
      obtain ⟨h1,h2⟩ := sampled_secret_bounds ref _ s1 s2 hk (by omega) hS'
      have hCan1 : ∀ j < p.l.val, Canonical s1.val[j]! := fun j hj x hx => (h1 _ (by omega) _ hx).1
      have hCan2 : ∀ j < p.k.val, Canonical s2.val[j]! := fun j hj x hx => (h2 _ (by omega) _ hx).1
      have hFit1 : FitsCoefficients s1 p.l.val p.eta_width.val p.eta.val := by
        rw [hL,hWidth,hEta]; exact fits_small _ _ _ _ hCap h1
      have hFit2 : FitsCoefficients s2 p.k.val p.eta_width.val p.eta.val := by
        rw [hK,hWidth,hEta]; exact fits_small _ _ _ _ hCap h2
      simp only [↓reduceIte]
      step with ntt_vector_spec s1 p.l (by omega) hCan1 as ⟨hat,hHat⟩
      have hHat' : ∀ j < p.l.val, Canonical hat.val[j]! := fun j hj => (hHat j hj).1
      have hHatRef : (takeMapped toPoly hat ref.l).toArray = refS1.map Fips204.ntt := by
        exact vector_ntt_view s1 hat ref.l (by omega) (fun j hj => (hHat j (by omega)).2)
      step with round_rows p.k p.l a s2 _ hat _ 0#usize _ hK' hL' hA' hCan2 hHat'
        as ⟨low,high,scratch,hRound⟩
      have hRound' : ∀ i < ref.k, ∀ j < 256,
          (coeffAt low i j, coeffAt high i j) = roundedMatrix a ref.l hat s2 i j := by
        simpa [hK,hL] using hRound
      obtain ⟨hFitLow,hFitHigh⟩ := rounded_bounds ref a hat s2 low high hRound'
      obtain ⟨hLow,hHigh⟩ := rounded_views ref a hat s2 low high hk hl hRound'
      rw [hHatRef] at hLow hHigh
      step
      step
      step as ⟨rho',hRho',hRhoLen'⟩
      have hRhoBytes' : bvals rho' = seeds.take 32 := by
        rw [prefix_bytes (put expanded) rho' 32 (by simpa only [Array.val_to_slice] using hRho'),hExp']
      have hr' : rho'.length = 32 := by scalar_tac
      have hPk : pk.length = 32+320*p.k.val := by simp [hpk,hK,ref,Fips204.Params.pkLen,Nat.mul_comm]
      step with pk_encode_spec p rho' high pk hK' hr' hPk (by simpa only [hK] using hFitHigh)
        as ⟨outPk,hPkLen,hPkBytes⟩
      step as ⟨tr,backTr,hTr,hBackTr⟩
      step with keccak.shake256_spec outPk tr as ⟨digest,hD,hDigest⟩
      have hTrBytes : abytes (backTr digest) = Fips202.shake256 (bvals outPk) 64 :=
        expand_shake_array _ _ _ _ _ hTr hBackTr hD hDigest
      step as ⟨key,hKey,hKeyLen⟩
      have hKeyBytes : bvals key = seeds.drop 96 := by
        have he : bvals key = (abytes (put expanded)).drop 96 := by
          simp [bvals,hKey,abytes,List.map_drop]
        rw [he,hExp']
      have hKeyLen' : key.length = 32 := by scalar_tac
      step with sk_encode_spec p ref hp rho' key (backTr digest) ⟨s1,s2,low⟩ sk hK' hL'
        (by omega) (by omega) hr' hKeyLen' hsk hFit1 hFit2 (by simpa only [hK] using hFitLow)
        as ⟨outSk,_,hSkBytes⟩
      step*
      rw [hRhoBytes',hK,hHigh] at hPkBytes
      rw [hRhoBytes',hKeyBytes,hTrBytes,hPkBytes,hK,hL,hLow] at hSkBytes
      simp [Fips204.keyGenInternal,abytes_length,ref,seeds,hSome,hS',specRounded,hPkBytes,hSkBytes,
        refA,refS1,refS2]

end qum.mldsa
