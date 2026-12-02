import QumProofs.MldsaSignMath
import QumProofs.MldsaSignLoop
import QumProofs.MldsaSigCodec
import QumProofs.MldsaVerify
import QumProofs.MldsaExpandMask

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Coefficients Canonical toPoly)
open qum.mldsa.sampling (matrixPrefix takeMapped)

private abbrev Matrix := Array (Array Coefficients 7#usize) 8#usize
private abbrev Hints := Array (Array U8 256#usize) 8#usize

def signingState (p : Fips204.Params) (a : Matrix) (s : SecretPolys) (mu seed : Array U8 64#usize) :
    Fips204.SignState :=
  ⟨(matrixPrefix a p.l p.k).toArray, abytes mu, abytes seed,
    (takeMapped toPoly s.s1 p.l).toArray, (takeMapped toPoly s.s2 p.k).toArray, (takeMapped toPoly s.t0 p.k).toArray⟩

private def challengeProduct (c : Fips204.Poly) (v : Fips204.Vector) : Fips204.Vector :=
  v.map (fun x => Fips204.nttInv (Fips204.product c x))

private def responses (p : Fips204.Params) (y cs : Fips204.Vector) : Fips204.Vector :=
  (List.range p.l).toArray.map fun i => Fips204.map₂ Fips204.add y[i]! cs[i]!

private def shortResidues (p : Fips204.Params) (w cs : Fips204.Vector) : Fips204.Vector :=
  (List.range p.k).toArray.map fun i => Fips204.map₂ Fips204.sub w[i]! cs[i]!

private def hintRows (p : Fips204.Params) (r t : Fips204.Vector) : Fips204.Vector :=
  (List.range p.k).toArray.map fun i =>
    Fips204.map₂ (fun a b => Fips204.makeHint p.gamma2 (Fips204.sub 0 b) (Fips204.add a b)) r[i]! t[i]!

private def weight (h : Fips204.Vector) : Nat :=
  h.foldl (fun n row => row.foldl (· + ·) n) 0

private def attempt (p : Fips204.Params) (commitment : Fips204.Bytes) (z r t h : Fips204.Vector) : Fips204.Attempt :=
  if Fips204.within (p.gamma1-p.beta) z ∧
      Fips204.within (p.gamma2-p.beta) (r.map (Array.map (Fips204.modQ ∘ Fips204.lowBits p.gamma2))) ∧
      Fips204.within p.gamma2 t ∧ weight h ≤ p.omega then
    .accepted (Fips204.sigEncode p commitment z h)
  else .retry

private theorem decision_spec (z r t : Bool) (n limit : Nat) (bytes : Fips204.Bytes) :
    (if !z || !r then Fips204.Attempt.retry else if !t then .retry
      else if n > limit then .retry else .accepted bytes) =
        if z ∧ r ∧ t ∧ n ≤ limit then .accepted bytes else .retry := by
  by_cases h : n ≤ limit <;> cases z <;> cases r <;> cases t <;> simp [h]

private theorem attempt_reference (p : Fips204.Params) (s : Fips204.SignState) (nonce : Nat) :
    Fips204.signIteration p s nonce =
      let y := Fips204.expandMask p s.seed nonce
      let w := (Fips204.matrixProduct s.a (y.map Fips204.ntt)).map Fips204.nttInv
      let commitment := Fips204.commitmentHash p s.mu (w.map (Array.map (Fips204.highBits p.gamma2)))
      match Fips204.sampleInBall p commitment with
      | none => .exhausted
      | some c =>
        let cHat := Fips204.ntt c
        let z := responses p y (challengeProduct cHat s.s1Hat)
        let r := shortResidues p w (challengeProduct cHat s.s2Hat)
        let t := challengeProduct cHat s.t0Hat
        attempt p commitment z r t (hintRows p r t) := by
  let y := Fips204.expandMask p s.seed nonce
  let w := (Fips204.matrixProduct s.a (y.map Fips204.ntt)).map Fips204.nttInv
  let commit := Fips204.commitmentHash p s.mu (w.map (Array.map (Fips204.highBits p.gamma2)))
  change Fips204.signIteration p s nonce = match Fips204.sampleInBall p commit with
    | none => .exhausted
    | some c =>
      let cHat := Fips204.ntt c
      let z := responses p y (challengeProduct cHat s.s1Hat)
      let r := shortResidues p w (challengeProduct cHat s.s2Hat)
      let t := challengeProduct cHat s.t0Hat
      attempt p commit z r t (hintRows p r t)
  cases h : Fips204.sampleInBall p commit with
  | none =>
    unfold Fips204.signIteration
    dsimp only [Id.run]
    have he := h
    simp only [commit,w,y] at he
    rw [he]
    rfl
  | some c =>
    let cHat := Fips204.ntt c
    let z := responses p y (challengeProduct cHat s.s1Hat)
    let r := shortResidues p w (challengeProduct cHat s.s2Hat)
    let t := challengeProduct cHat s.t0Hat
    let hint := hintRows p r t
    let zOk := Fips204.within (p.gamma1-p.beta) z
    let rOk := Fips204.within (p.gamma2-p.beta) (r.map (Array.map (Fips204.modQ ∘ Fips204.lowBits p.gamma2)))
    let tOk := Fips204.within p.gamma2 t
    let fromLoop : Fips204.Attempt := if !zOk || !rOk then .retry else if !tOk then .retry
      else if weight hint > p.omega then .retry else .accepted (Fips204.sigEncode p commit z hint)
    have he : Fips204.signIteration p s nonce = fromLoop := by
      unfold Fips204.signIteration
      dsimp only [Id.run]
      have he' := h
      simp only [commit,w,y] at he'
      rw [he']
      rfl
    rw [he]
    change fromLoop = attempt p commit z r t hint
    exact decision_spec zOk rOk tOk (weight hint) p.omega _

private theorem zero_coeff : Canonical (Array.repeat 256#usize 0#u32) := by
  intro x hx
  rw [Array.repeat_val] at hx
  rw [List.eq_of_mem_replicate hx]
  decide

private theorem zero_rows (n : Nat) (hn : n ≤ 8) (i : Nat) (hi : i < n) :
    Canonical (Array.repeat 8#usize (Array.repeat 256#usize 0#u32)).val[i]! := by
  rw [Array.repeat_val,getElem!_pos _ i (by simp; omega),List.getElem_replicate]
  exact zero_coeff

private theorem mask_canonical (p : Fips204.Params) (v : PolyVector) (seed : List Nat) (nonce : Nat)
    (hl : p.l ≤ 8) (h : (takeMapped toPoly v p.l).toArray = Fips204.expandMask p seed nonce) :
    ∀ i < p.l, Canonical v.val[i]! := by
  intro i hi
  have he := vector_get toPoly v p.l i hi hl
  rw [h,Fips204.expandMask,map_get _ _ _ (by simpa using hi)] at he
  apply canonical_of_poly
  rw [← he]
  exact signed_poly_canonical _ _ _

private theorem matrix_views (p : Fips204.Params) (a : Matrix) (v w high : PolyVector)
    (hk : p.k ≤ 8) (hl : p.l ≤ 7)
    (h : ∀ i < p.k, toPoly w.val[i]! = maskProduct a p.l v i ∧
      toPoly high.val[i]! = (maskProduct a p.l v i).map (Fips204.highBits p.gamma2)) :
    let wRef := (Fips204.matrixProduct (matrixPrefix a p.l p.k).toArray
      (takeMapped toPoly v p.l).toArray).map Fips204.nttInv
    (takeMapped toPoly w p.k).toArray = wRef ∧
      (takeMapped toPoly high p.k).toArray = wRef.map (Array.map (Fips204.highBits p.gamma2)) := by
  let az := Fips204.matrixProduct (matrixPrefix a p.l p.k).toArray (takeMapped toPoly v p.l).toArray
  have ha : az.size = p.k := by unfold az Fips204.matrixProduct matrixPrefix; rw [_root_.Array.size_map]; exact vector_size _ _ _ hk
  have hw : ∀ i < p.k, (az.map Fips204.nttInv)[i]! = maskProduct a p.l v i := by
    intro i hi
    rw [map_get _ _ _ (by omega),maskProduct,productRow_eq _ _ _ _ _ hk hl hi]
  refine ⟨?_,?_⟩
  · change _ = az.map Fips204.nttInv
    apply array_eq_at (h := by simp [vector_size toPoly w _ hk,ha])
    intro i hi
    have hI : i < p.k := by simpa only [vector_size toPoly w _ hk] using hi
    rw [vector_get toPoly w _ _ hI hk,hw _ hI,(h i hI).1]
  · change _ = (az.map Fips204.nttInv).map _
    apply array_eq_at (h := by simp [vector_size toPoly high _ hk,ha])
    intro i hi
    have hI : i < p.k := by simpa only [vector_size toPoly high _ hk] using hi
    rw [vector_get toPoly high _ _ hI hk,map_get _ _ _ (by simpa [ha] using hI),hw _ hI,(h i hI).2]

private theorem high_fits (p : Fips204.Params) (out w : PolyVector)
    (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888) (hWidth : (Fips204.q-1)/(2*p.gamma2) ≤ 2^p.w1Width)
    (hQ : (Fips204.q-1)/(2*p.gamma2) ≤ Fips204.q)
    (h : ∀ i < p.k, Canonical w.val[i]! ∧ toPoly out.val[i]! = (toPoly w.val[i]!).map (Fips204.highBits p.gamma2)) :
    ∀ i < p.k, Canonical out.val[i]! ∧ ∀ x ∈ out.val[i]!.val, x.val < 2^p.w1Width := by
  intro i hi
  obtain ⟨hCan,he⟩ := h i hi
  have hBound (j : Nat) (hj : j < 256) : (toPoly out.val[i]!)[j]! < (Fips204.q-1)/(2*p.gamma2) := by
    rw [he,map_get _ _ _ (by simpa using hj)]
    have hc : (toPoly w.val[i]!)[j]! < Fips204.q := by
      rw [arith.poly_get _ _ (by simpa using hj)]
      exact arith.canonical_get hCan _ _
    exact (arith.decompose_bounds _ _ hc hg).1
  exact ⟨poly_bound _ _ (fun j hj => lt_of_lt_of_le (hBound j hj) hQ),
    poly_bound _ _ (fun j hj => lt_of_lt_of_le (hBound j hj) hWidth)⟩

private theorem product_entry (c : Coefficients) (v : PolyVector) (n i : Nat) (hi : i < n) (hn : n ≤ 8) :
    (challengeProduct (toPoly c) (takeMapped toPoly v n).toArray)[i]! = challengeTimes c v.val[i]! := by
  rw [challengeProduct,map_get _ _ _ (by rwa [vector_size toPoly v _ hn]),vector_get toPoly v _ _ hi hn]
  rfl

private theorem response_view (p : Fips204.Params) (c : Coefficients) (y s z : PolyVector)
    (hl : p.l ≤ 8)
    (h : ∀ i < p.l, ∀ j < 256, coeffAt z i j = signResponse c y s i j) :
    (takeMapped toPoly z p.l).toArray =
      responses p (takeMapped toPoly y p.l).toArray (challengeProduct (toPoly c) (takeMapped toPoly s p.l).toArray) := by
  unfold responses
  rw [List.range_eq_range']
  apply vector_from_range z p.l 0 _ hl
  intro i hi
  simp only [Nat.zero_add]
  apply array_eq_at (h := by simp [Fips204.map₂,Fips204.n])
  intro j hj
  have hJ : j < 256 := by simpa using hj
  rw [map₂_get _ _ _ _ hJ,vector_get toPoly y _ _ hi hl,product_entry _ _ _ _ hi hl]
  exact h i hi j hJ

private theorem all_entries (v : Fips204.Vector) (bound n : Nat) (hN : v.size = n)
    (hRows : ∀ j < n, v[j]!.size = 256) :
    Fips204.within bound v = true ↔ ∀ i < n, ∀ j < 256, inBound bound (v[i]!)[j]! := by
  unfold Fips204.within
  rw [_root_.Array.all_eq_true]
  constructor
  · intro h i hi j hj
    have hI : i < v.size := by rwa [hN]
    have hJ : j < v[i]!.size := by rwa [hRows _ hi]
    rw [getElem!_pos (v[i]!) j hJ]
    have hv := h i hI
    rw [← getElem!_pos v i hI,_root_.Array.all_eq_true] at hv
    exact hv j hJ
  · intro h i hi
    rw [_root_.Array.all_eq_true]
    intro j hj
    have hI : i < n := by rwa [hN] at hi
    have hJ : j < 256 := by rwa [← hRows _ hI,getElem!_pos v i hi]
    simpa only [getElem!_pos v i hi,getElem!_pos (v[i]'hi) j hj,inBound] using h i hI j hJ

private theorem vector_within (v : PolyVector) (bound n : Nat) (hn : n ≤ 8) :
    Fips204.within bound (takeMapped toPoly v n).toArray = true ↔
      ∀ i < n, ∀ j < 256, inBound bound (coeffAt v i j) := by
  rw [all_entries _ _ _ (vector_size toPoly v _ hn) (by intro i hi; rw [vector_get toPoly v _ _ hi hn]; simp)]
  constructor <;> intro h i hi j hj <;> simpa only [vector_get toPoly v _ _ hi hn,coeffAt] using h i hi j hj

private theorem responses_fit (z : PolyVector) (n width g beta : Nat) (hWidth : 2*g ≤ 2^width)
    (hc : ∀ i < n, Canonical z.val[i]!)
    (h : ∀ i < n, ∀ j < 256, inBound (g-beta) (coeffAt z i j)) :
    FitsCoefficients z n width g := by
  intro i hi
  refine ⟨hc i hi,?_⟩
  intro x hx
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
  have hJ : j < 256 := by simpa using hj
  have hb := h i hi j hJ
  rw [coeffAt,arith.poly_get _ _ hj,he,inBound,decide_eq_true_eq] at hb
  let a := Fips204.centeredMod Fips204.q x.val
  change a.natAbs < g-beta at hb
  have hLo : -a ≤ (a.natAbs : Int) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -a))
  have hHi := Int.le_natAbs (a := a)
  omega

private theorem hint_get (h : Hints) (i j : Nat) (hj : j < 256) :
    (codec.hintPoly h.val[i]!)[j]! = hintCoeff h i j := by
  unfold codec.hintPoly hintCoeff
  have hA : j < (abytes h.val[i]!).length := by simpa [abytes_length] using hj
  rw [getElem!_pos (abytes h.val[i]!).toArray j (by simpa using hA),List.getElem_toArray]
  simp only [abytes,List.getElem_map]
  exact congrArg (·.val : U8 → Nat) (getElem!_pos h.val[i]!.val j (by simpa using hj)).symm

private theorem hint_weight (p : Fips204.Params) (h : Hints) (hk : p.k ≤ 8) (f : Nat → Nat → Nat)
    (he : ∀ i < p.k, ∀ j < 256, hintCoeff h i j = f i j) :
    weight (codec.hintsAt h p.k) = ((List.range' 0 p.k).map fun i => ((List.range' 0 256).map (f i)).sum).sum := by
  unfold weight
  rw [← _root_.Array.foldl_toList,codec.weight_list,Nat.zero_add]
  congr 1
  apply List.ext_getElem
  · simp [codec.hintsAt,takeMapped,Nat.min_eq_left hk]
  · intro i hi hI
    have hK : i < p.k := by simpa using hI
    have hSize : (codec.hintsAt h p.k).size = p.k := vector_size codec.hintPoly h _ hk
    simp only [List.getElem_map,_root_.Array.getElem_toList,List.getElem_range',Nat.one_mul,Nat.zero_add]
    rw [← getElem!_pos (codec.hintsAt h p.k) i (by omega),show (codec.hintsAt h p.k)[i]! = codec.hintPoly h.val[i]! from
      vector_get codec.hintPoly h _ _ hK hk]
    congr 1
    apply List.ext_getElem (by simp [codec.hintPoly,abytes_length])
    intro j hj hJ
    have hJ' : j < 256 := by simpa using hJ
    rw [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,_root_.Array.getElem_toList,
      ← getElem!_pos (codec.hintPoly h.val[i]!) j (by simpa using hj),hint_get _ _ _ hJ',he _ hK _ hJ']

private theorem fold_size {α : Type} (xs : List α) (f : Fips204.Poly → α → Fips204.Poly)
    (hf : ∀ a x, (f a x).size = a.size) (a : Fips204.Poly) : (xs.foldl f a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,hf]

private theorem challenge_size (c s : Coefficients) : (challengeTimes c s).size = 256 := by
  have layer_size (a : Fips204.Poly) (len : Nat) : (Fips204.layer true len a).size = a.size := by
    unfold Fips204.layer
    refine fold_size _ (Fips204.layerStep true len) (fun b i => ?_) a
    unfold Fips204.layerStep Fips204.group
    refine fold_size _ (Fips204.groupStep true len _) (fun v j => ?_) b
    simp only [Fips204.groupStep,_root_.Array.size_set!]
  have hProd : (Fips204.product (toPoly c) (toPoly s)).size = 256 := by
    simp only [Fips204.product,Fips204.map₂,_root_.Array.size_map,List.size_toArray,List.length_range,Fips204.n]
  change ((_ : Fips204.Poly).map (Fips204.mul 8347681)).size = 256
  rw [_root_.Array.size_map]
  exact (fold_size [1,2,4,8,16,32,64,128] (fun a len => Fips204.layer true len a) layer_size
    (Fips204.product (toPoly c) (toPoly s))).trans hProd

private theorem hint_view_of_coefficients (h : Hints) (n : Nat) (hn : n ≤ 8)
    (r t : Fips204.Vector) (f : Nat → Nat → Nat)
    (he : ∀ i < n, ∀ j < 256, hintCoeff h i j = f (r[i]!)[j]! (t[i]!)[j]!) :
    codec.hintsAt h n = (List.range n).toArray.map (fun i => Fips204.map₂ f r[i]! t[i]!) := by
  have hSize : (codec.hintsAt h n).size = n := vector_size codec.hintPoly h _ hn
  apply array_eq_at (h := by rw [hSize]; simp)
  intro i hi
  have hI : i < n := by rwa [hSize] at hi
  rw [show (codec.hintsAt h n)[i]! = codec.hintPoly h.val[i]! from vector_get codec.hintPoly h _ _ hI hn,
    map_get _ _ _ (by simpa using hI),range_get _ _ hI]
  apply array_eq_at (h := by simp only [codec.hintPoly,abytes_length,Fips204.map₂,Fips204.n,
    List.size_toArray,_root_.Array.size_map,List.length_range]; rfl)
  intro j hj
  have hJ : j < 256 := by simpa [codec.hintPoly,abytes_length] using hj
  exact (hint_get h i j hJ).trans ((he i hI j hJ).trans (map₂_get f r[i]! t[i]! j hJ).symm)

private theorem hint_view_of_rows (p : Fips204.Params) (c : Coefficients) (s : SecretPolys) (w : PolyVector)
    (h : Hints) (hk : p.k ≤ 8)
    (he : ∀ i < p.k, ∀ j < 256, hintCoeff h i j = hintAt p.gamma2 c s w i j)
    (r t : Fips204.Vector)
    (hrGet : ∀ i < p.k, r[i]! =
      Fips204.map₂ Fips204.sub (toPoly w.val[i]!) (challengeTimes c s.s2.val[i]!))
    (htGet : ∀ i < p.k, t[i]! = challengeTimes c s.t0.val[i]!) :
    codec.hintsAt h p.k = hintRows p r t := by
  let f := fun a b => Fips204.makeHint p.gamma2 (Fips204.sub 0 b) (Fips204.add a b)
  apply hint_view_of_coefficients h p.k hk r t f
  intro i hi j hj
  have hr := (congrArg (fun a : Fips204.Poly => a[j]!) (hrGet i hi)).trans
    (map₂_get Fips204.sub (toPoly w.val[i]!) (challengeTimes c s.s2.val[i]!) j hj)
  have ht := congrArg (fun a : Fips204.Poly => a[j]!) (htGet i hi)
  exact (he i hi j hj).trans (congrArg₂ f hr.symm ht.symm)

private theorem mapped_row (v : Fips204.Vector) (f : Nat → Nat) (i : Nat) (hi : i < v.size)
    (hrow : (v[i]!).size = 256) :
    let a := (v.map (Array.map f))[i]!
    a.size = 256 ∧ ∀ j < 256, a[j]! = f (v[i]!)[j]! := by
  dsimp only
  rw [map_get (Array.map f) v i hi]
  refine ⟨by rwa [_root_.Array.size_map],?_⟩
  intro j hj
  exact map_get f (v[i]!) j (by rwa [hrow])

private theorem within_values (v : Fips204.Vector) (n bound : Nat)
    (hv : v.size = n) (hrow : ∀ i < n, v[i]!.size = 256)
    (f : Nat → Nat → Nat) (hf : ∀ i < n, ∀ j < 256, (v[i]!)[j]! = f i j) :
    (∀ i < n, ∀ j < 256, inBound bound (f i j)) ↔ Fips204.within bound v = true := by
  rw [all_entries v bound n hv hrow]
  constructor
  · intro h i hi j hj
    rw [hf i hi j hj]
    exact h i hi j hj
  · intro h i hi j hj
    rw [← hf i hi j hj]
    exact h i hi j hj

private theorem within_mapped_values (v : Fips204.Vector) (n bound : Nat)
    (hv : v.size = n) (hrow : ∀ i < n, v[i]!.size = 256)
    (f : Nat → Nat → Nat) (hf : ∀ i < n, ∀ j < 256, (v[i]!)[j]! = f i j) (g : Nat → Nat) :
    (∀ i < n, ∀ j < 256, inBound bound (g (f i j))) ↔
      Fips204.within bound (v.map (Array.map g)) = true := by
  have h (i : Nat) (hi : i < n) := mapped_row v g i (by rwa [hv]) (hrow i hi)
  apply within_values _ n bound (by rw [_root_.Array.size_map,hv]) (fun i hi => (h i hi).1)
  intro i hi j hj
  exact ((h i hi).2 j hj).trans (congrArg g (hf i hi j hj))

private theorem row_tests {k : Nat} {a b : Nat → Nat → Prop} :
    (∀ i < k, ∀ j < 256, a i j ∧ b i j) ↔
      (∀ i < k, ∀ j < 256, a i j) ∧ (∀ i < k, ∀ j < 256, b i j) := by
  exact ⟨fun h => ⟨fun i hi j hj => (h i hi j hj).1,fun i hi j hj => (h i hi j hj).2⟩,
    fun h i hi j hj => ⟨h.1 i hi j hj,h.2 i hi j hj⟩⟩

set_option maxRecDepth 4096 in
private theorem hint_norms_of_rows (p : Fips204.Params) (c : Coefficients) (s : SecretPolys) (w : PolyVector)
    (r t : Fips204.Vector) (hr : r.size = p.k) (ht : t.size = p.k)
    (hrGet : ∀ i < p.k, r[i]! =
      Fips204.map₂ Fips204.sub (toPoly w.val[i]!) (challengeTimes c s.s2.val[i]!))
    (htGet : ∀ i < p.k, t[i]! = challengeTimes c s.t0.val[i]!) :
    (∀ i < p.k, ∀ j < 256, hintWithin p.gamma2 p.beta c s w i j) ↔
      Fips204.within (p.gamma2-p.beta) (r.map (Array.map (Fips204.modQ ∘ Fips204.lowBits p.gamma2))) = true ∧
      Fips204.within p.gamma2 t = true := by
  let f := fun i j => Fips204.sub (coeffAt w i j) (challengeTimes c s.s2.val[i]!)[j]!
  let g := fun i j : Nat => (challengeTimes c s.t0.val[i]!)[j]!
  let low : Nat → Nat := Fips204.modQ ∘ Fips204.lowBits p.gamma2
  have hrRow (i : Nat) (hi : i < p.k) : (r[i]!).size = 256 := by
    rw [hrGet _ hi]
    simp only [Fips204.map₂,_root_.Array.size_map,List.size_toArray,List.length_range,Fips204.n]
  have htrow (i : Nat) (hi : i < p.k) : t[i]!.size = 256 :=
    (congrArg _root_.Array.size (htGet i hi)).trans (challenge_size _ _)
  have hfr (i : Nat) (hi : i < p.k) (j : Nat) (hj : j < 256) : (r[i]!)[j]! = f i j :=
    (congrArg (fun a : Fips204.Poly => a[j]!) (hrGet i hi)).trans
      (map₂_get Fips204.sub (toPoly w.val[i]!) (challengeTimes c s.s2.val[i]!) j hj)
  have hgt (i : Nat) (hi : i < p.k) (j : Nat) (_ : j < 256) : (t[i]!)[j]! = g i j :=
    congrArg (fun a : Fips204.Poly => a[j]!) (htGet i hi)
  have ha := within_mapped_values r p.k (p.gamma2-p.beta) hr hrRow f hfr low
  have hb := within_values t p.k p.gamma2 ht htrow g hgt
  exact row_tests.trans (and_congr ha hb)

private theorem hint_views (p : Fips204.Params) (c : Coefficients) (s : SecretPolys) (w : PolyVector)
    (h : Hints) (hk : p.k ≤ 8)
    (he : ∀ i < p.k, ∀ j < 256, hintCoeff h i j = hintAt p.gamma2 c s w i j) :
    let r := shortResidues p (takeMapped toPoly w p.k).toArray
      (challengeProduct (toPoly c) (takeMapped toPoly s.s2 p.k).toArray)
    let t := challengeProduct (toPoly c) (takeMapped toPoly s.t0 p.k).toArray
    (codec.hintsAt h p.k = hintRows p r t) ∧
      ((∀ i < p.k, ∀ j < 256, hintWithin p.gamma2 p.beta c s w i j) ↔
        Fips204.within (p.gamma2-p.beta) (r.map (Array.map (Fips204.modQ ∘ Fips204.lowBits p.gamma2))) = true ∧
        Fips204.within p.gamma2 t = true) := by
  let r := shortResidues p (takeMapped toPoly w p.k).toArray
    (challengeProduct (toPoly c) (takeMapped toPoly s.s2 p.k).toArray)
  let t := challengeProduct (toPoly c) (takeMapped toPoly s.t0 p.k).toArray
  have hr : r.size = p.k := by simp [r,shortResidues]
  have ht : t.size = p.k := by
    unfold t challengeProduct
    rw [_root_.Array.size_map,vector_size toPoly s.t0 _ hk]
  have hrGet (i : Nat) (hi : i < p.k) : r[i]! =
      Fips204.map₂ Fips204.sub (toPoly w.val[i]!) (challengeTimes c s.s2.val[i]!) := by
    unfold r shortResidues
    rw [map_get _ _ _ (by simpa using hi),range_get _ _ hi,vector_get toPoly w _ _ hi hk,product_entry _ _ _ _ hi hk]
  have htGet (i : Nat) (hi : i < p.k) : t[i]! = challengeTimes c s.t0.val[i]! := product_entry _ _ _ _ hi hk
  exact ⟨hint_view_of_rows p c s w h hk he r t hrGet htGet,
    hint_norms_of_rows p c s w r t hr ht hrGet htGet⟩

private theorem verdict (ball : U8) (bad : U32) (over : Bool) (hBall : ball = 0#u8 ∨ ball = 1#u8) :
    let combined := bad ||| UScalar.cast_fromBool .U32 over
    let accept : U8 := UScalar.cast_fromBool .U8 (combined = 0#u32)
    (accept &&& ball, (1#u8) ^^^ ball) =
      if ball = 0#u8 then (0#u8,1#u8)
      else if bad.val = 0 ∧ over = false then (1#u8,0#u8) else (0#u8,0#u8) := by
  dsimp only
  have hCast : (UScalar.cast_fromBool .U32 over).val = 0 ↔ over = false := by cases over <;> decide
  have hZero : (bad ||| UScalar.cast_fromBool .U32 over) = 0#u32 ↔ bad.val = 0 ∧ over = false := by
    have he : (bad ||| UScalar.cast_fromBool .U32 over) = 0#u32 ↔
        (bad ||| UScalar.cast_fromBool .U32 over).val = 0 := by scalar_tac
    rw [he,UScalar.val_or,Nat.or_eq_zero_iff,hCast]
  by_cases h : bad.val = 0 ∧ over = false
  · have he : (bad ||| UScalar.cast_fromBool .U32 over) = 0#u32 := hZero.mpr h
    have hd : decide ((bad ||| UScalar.cast_fromBool .U32 over) = 0#u32) = true := decide_eq_true he
    rw [hd,ite_eq_left h]
    rcases hBall with rfl | rfl <;> decide
  · have he : (bad ||| UScalar.cast_fromBool .U32 over) ≠ 0#u32 := fun hz => h (hZero.mp hz)
    have hd : decide ((bad ||| UScalar.cast_fromBool .U32 over) = 0#u32) = false := decide_eq_false_iff_not.mpr he
    rw [hd,ite_eq_right h]
    rcases hBall with rfl | rfl <;> decide

private theorem encode_candidate (p : Params) (ref : Fips204.Params) (hp : p.Matches ref)
    (commit : Array U8 64#usize) (z : PolyVector) (h : Hints) (sig : Slice U8)
    (hk : p.k.val ≤ 8) (hl : p.l.val ≤ 7) (hg : p.gamma1.val ≤ 524288) (ho : p.omega.val < 256)
    (hw : 1 ≤ p.z_width.val ∧ p.z_width.val ≤ 20) (hc : p.commitment_len.val ≤ 64)
    (hLen : sig.length = ref.sigLen)
    (hz : FitsCoefficients z p.l.val p.z_width.val p.gamma1.val)
    (hb : ∀ i < p.k.val, ∀ x ∈ h.val[i]!.val, x.val ≤ 1)
    (hWeight : weight (codec.hintsAt h p.k.val) ≤ p.omega.val) :
    encodeAccepted p ⟨commit,z,h⟩ sig ⦃ out =>
      bvals out = Fips204.sigEncode ref ((abytes commit).take ref.cLen)
        (takeMapped toPoly z ref.l).toArray (codec.hintsAt h ref.k) ⦄ := by
  unfold encodeAccepted
  dsimp only
  have hC := hp.2.2.2.2.2.2.2.1
  step as ⟨cs,hCS,hCL⟩
  have hs : bvals cs = (abytes commit).take ref.cLen := by
    simp [bvals,hCS,List.slice,List.map_take,abytes,hC]
  step with codec.sig_encode_spec p ref hp cs z h sig hk hl hg ho hw hCL hLen hz hb hWeight as ⟨out,_,he⟩
  simpa only [hs,hp.1,hp.2.1] using he

private theorem binary_hints (h : Hints) (n g : Nat) (c : Coefficients) (s : SecretPolys) (w : PolyVector)
    (hBits : ∀ i < n, ∀ j < 256, hintCoeff h i j = hintAt g c s w i j) :
    ∀ i < n, ∀ x ∈ h.val[i]!.val, x.val ≤ 1 := by
  intro i hi x hx
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
  have hJ : j < 256 := by simpa using hj
  rw [← he,← getElem!_pos h.val[i]!.val j hj,show h.val[i]!.val[j]!.val = hintCoeff h i j from rfl,
    hBits i hi j hJ,hintAt,Fips204.makeHint]
  split <;> decide

/-- Each extracted signing attempt returns the FIPS 204 decision. When it
    accepts, its candidate encodes to the same bytes in the caller's buffer. -/
theorem sign_iteration_spec (set : Fips204.ParameterSet) (p : Params) (hp : p.Matches set.params)
    (a : Matrix) (s : SecretPolys) (mu seed : Array U8 64#usize) (sig : Slice U8)
    (hLen : sig.length = set.params.sigLen)
    (ha : ∀ i < set.params.k, ∀ j < set.params.l, Canonical a.val[i]!.val[j]!)
    (hs1 : ∀ i < set.params.l, Canonical s.s1.val[i]!)
    (hs2 : ∀ i < set.params.k, Canonical s.s2.val[i]!)
    (ht0 : ∀ i < set.params.k, Canonical s.t0.val[i]!) :
    SignIterationMatches p a s mu seed (Fips204.signIteration set.params (signingState set.params a s mu seed)) sig := by
  let ref := set.params
  have hK : p.k.val = ref.k := hp.1
  have hL : p.l.val = ref.l := hp.2.1
  have hE : p.eta.val = ref.eta := hp.2.2.1
  have hTau : p.tau.val = ref.tau := hp.2.2.2.1
  have hG1 : p.gamma1.val = ref.gamma1 := hp.2.2.2.2.1
  have hG2 : p.gamma2.val = ref.gamma2 := hp.2.2.2.2.2.1
  have hOmega : p.omega.val = ref.omega := hp.2.2.2.2.2.2.1
  have hC : p.commitment_len.val = ref.cLen := hp.2.2.2.2.2.2.2.1
  have hZ : p.z_width.val = ref.zWidth := hp.2.2.2.2.2.2.2.2.2.1
  have hk : ref.k ≤ 8 := by cases set <;> decide
  have hl : ref.l ≤ 7 := by cases set <;> decide
  have ht : ref.tau ≤ 64 := by cases set <;> decide
  have hEta : ref.eta ≤ 4 := by cases set <;> decide
  have hGamma1 : ref.gamma1 ≤ 2^19 := by cases set <;> decide
  have hGamma2 : ref.gamma2 = 95232 ∨ ref.gamma2 = 261888 := by cases set <;> decide
  have hGamma : p.gamma2 = 95232#u32 ∨ p.gamma2 = 261888#u32 := by scalar_tac
  have hWide : 1 ≤ ref.zWidth ∧ ref.zWidth ≤ 20 := by cases set <;> decide
  have hHigh : 1 ≤ ref.w1Width ∧ ref.w1Width ≤ 20 := by cases set <;> decide
  have hRoom : 64+32*ref.w1Width*ref.k ≤ 1088 := by cases set <;> decide
  have hC64 : ref.cLen ≤ 64 := by cases set <;> decide
  have hSmall : ref.omega < 256 := by cases set <;> decide
  have hQ1 : ref.gamma1 ≤ Fips204.q := by cases set <;> decide
  have hQ2 : ref.gamma2 ≤ Fips204.q := by cases set <;> decide
  have hB1 : ref.beta ≤ ref.gamma1 := by cases set <;> decide
  have hB2 : ref.beta ≤ ref.gamma2 := by cases set <;> decide
  have hWidth : (Fips204.q-1)/(2*ref.gamma2) ≤ 2^ref.w1Width := by cases set <;> decide
  have hBound : (Fips204.q-1)/(2*ref.gamma2) ≤ Fips204.q := by cases set <;> decide
  have hFitZ : 2*ref.gamma1 ≤ 2^ref.zWidth := by cases set <;> decide
  unfold SignIterationMatches
  intro nonce candidate hNonce
  have hNonce' : nonce.val + ref.l ≤ Usize.max := by
    have hN : nonce.val < 821*ref.l := by simpa [Fips204.signAttempts,hL] using hNonce
    have hMax : 6000 ≤ Usize.max := by scalar_tac
    omega
  unfold sign_iteration
  step with sampling.expand_mask_spec p ref hp seed nonce candidate.z hl hGamma1 hWide hNonce' as ⟨y,hY⟩
  have hy := mask_canonical ref y (abytes seed) nonce.val (by omega) hY
  step with ntt_vector_spec y p.l (by omega) (by rw [hL]; exact hy) as ⟨yHat,hYHat⟩
  have hYHat' : (takeMapped toPoly yHat ref.l).toArray =
      (Fips204.expandMask ref (abytes seed) nonce.val).map Fips204.ntt := by
    rw [← hY]
    exact vector_ntt_view _ _ _ (by omega) (fun i hi => (hYHat i (by omega)).2)
  step with sign_matrix_rows_spec p.k p.l p.gamma2 a yHat _ _ 0#usize (by omega) (by omega) hGamma
      (by rw [hK,hL]; exact ha) (fun i hi => (hYHat i hi).1) (zero_rows _ (by omega))
      as ⟨w,high,hRows⟩
  have hw (i : Nat) (hi : i < ref.k) := hRows i (by omega)
  obtain ⟨hWView,hHighView⟩ := matrix_views ref a yHat w high hk hl
    (fun i hi => by simpa [hL,hG2] using (hw i hi).2)
  have hFits := high_fits ref high w hGamma2 hWidth hBound (fun i hi => by
    obtain ⟨hcan,hW,hHigh⟩ := hw i hi
    simp only [Nat.not_lt_zero,↓reduceIte] at hW hHigh
    exact ⟨hcan,by rw [hHigh,hW,hG2]⟩)
  step
  step with commitment_hash_spec p ref hp mu high candidate.commitment hk hHigh hRoom hC64 hFits as ⟨commit,hCommit⟩
  step
  step as ⟨commitment,hCommitment,hCommitmentLen⟩
  have hCommitBytes : bvals commitment = (abytes commit).take ref.cLen := by
    simp [bvals,hCommitment,List.slice,List.map_take,abytes,hC]
  step with sampling.sample_in_ball_canonical ref p.tau commitment hTau (by omega)
    as ⟨ball,c,hc,hBall,hSample⟩
  step with arith.ntt_spec c hc as ⟨cHat,hcHat,hCHat⟩
  step as ⟨tau,hT⟩
  have hT' : tau.val = ref.tau := by rw [hT,← hTau]; scalar_tac
  step as ⟨beta,hBeta⟩
  have hB : beta.val = ref.beta := by rw [hBeta,hT',hE,Fips204.Params.beta,Nat.mul_comm]
  step with sign_responses_spec p.l p.gamma1 s y 0#usize cHat beta 0#u32 _
    hcHat zero_coeff (by omega) (by omega) (by omega) (by rw [hL]; exact hs1) (by rw [hL]; exact hy)
    as ⟨same,z,bad,cs,hSame,hCs,hResp,hBad⟩
  subst same
  step with sign_hints_spec p.k p.gamma2 s candidate.h w 0#usize cHat beta bad cs _ 0#usize
    (by omega) (by scalar_tac) hGamma (by omega) (by omega) hcHat hCs zero_coeff
    (fun i hi => (hw i (by omega)).1) (by rw [hK]; exact hs2) (by rw [hK]; exact ht0) (by decide)
    as ⟨h,flag,_,_,total,hHints,hFlag,hTotal⟩
  step
  step
  step
  step
  step as ⟨over,hOver⟩
  step as ⟨combined,hCombined,_⟩
  step as ⟨accept,hAccept⟩
  step as ⟨first,hFirst,_⟩
  step as ⟨second,hSecond,_⟩
  simp only [Array.make_val,List.getElem!_cons_zero,List.getElem!_cons_succ]
  rw [UScalar.eq_of_val_eq hFirst,UScalar.eq_of_val_eq hSecond,
    UScalar.eq_of_val_eq (hAccept.trans (UScalar.cast_fromBool_val_eq _ _).symm),
    UScalar.eq_of_val_eq hCombined,UScalar.eq_of_val_eq (hOver.trans (UScalar.cast_fromBool_val_eq _ _).symm)]
  have hV := verdict ball flag (decide (total > p.omega)) hBall
  dsimp only at hV
  rw [hV,attempt_reference]
  dsimp only [signingState]
  rw [← hYHat',← hHighView,← hCommit,← hCommitBytes,← hSample]
  rcases hBall with hFail | hSuccess
  · simp [hFail,verdictBytes]
  · simp only [hSuccess,show 1#u8 ≠ 0#u8 by decide,↓reduceIte,← hCHat,← hY]
    rw [← hWView]
    let zRef := (takeMapped toPoly z ref.l).toArray
    let hRef := codec.hintsAt h ref.k
    let r := shortResidues ref (takeMapped toPoly w ref.k).toArray
      (challengeProduct (toPoly cHat) (takeMapped toPoly s.s2 ref.k).toArray)
    let t := challengeProduct (toPoly cHat) (takeMapped toPoly s.t0 ref.k).toArray
    have hR (i : Nat) (hi : i < ref.l) (j : Nat) (hj : j < 256) :
        coeffAt z i j = signResponse cHat y s.s1 i j := by
      simpa using (hResp i (by omega)).2 j hj
    have hz := response_view ref cHat y s.s1 z (by omega) hR
    have hBits (i : Nat) (hi : i < ref.k) (j : Nat) (hj : j < 256) :
        hintCoeff h i j = hintAt ref.gamma2 cHat s w i j := by
      simpa [hG2] using hHints i (by omega) j hj
    have hh := hint_views ref cHat s w h hk hBits
    rw [← hz,← hh.1]
    have hWeight : total.val = weight hRef := by
      change total.val = weight (codec.hintsAt h ref.k)
      rw [hTotal,hK,hG2,hint_weight ref h hk _ hBits]
      simp only [Nat.zero_add,Nat.sub_zero]
      rfl
    have hSmall' : decide (total > p.omega) = false ↔ weight hRef ≤ ref.omega := by
      have he : (total > p.omega) ↔ ref.omega < weight hRef := by change (p.omega.val < total.val) ↔ _; rw [hOmega,hWeight]
      simp [he]
    have hzGood : bad.val = 0 ↔ Fips204.within (ref.gamma1-ref.beta) zRef = true := by
      rw [hBad,hL,hG1,hB,vector_within z _ _ (by omega)]
      simp only [true_and,Nat.zero_le,forall_const]
      constructor
      · intro h i hi j hj
        rw [hR i hi j hj]
        exact h i hi j hj
      · intro h i hi j hj
        rw [← hR i hi j hj]
        exact h i hi j hj
    have hOther : flag.val = 0 ↔ bad.val = 0 ∧
        (∀ i < ref.k, ∀ j < 256, hintWithin ref.gamma2 ref.beta cHat s w i j) := by
      rw [hFlag,hK,hG2,hB]
      simp only [Nat.zero_le,forall_const]
    have hNorm : flag.val = 0 ↔ Fips204.within (ref.gamma1-ref.beta) zRef = true ∧
        Fips204.within (ref.gamma2-ref.beta) (r.map (Array.map (Fips204.modQ ∘ Fips204.lowBits ref.gamma2))) = true ∧
        Fips204.within ref.gamma2 t = true :=
      hOther.trans (and_congr hzGood hh.2)
    have hDecision : (flag.val = 0 ∧ decide (total > p.omega) = false) ↔
        (Fips204.within (ref.gamma1-ref.beta) zRef ∧
          Fips204.within (ref.gamma2-ref.beta) (r.map (Array.map (Fips204.modQ ∘ Fips204.lowBits ref.gamma2))) ∧
          Fips204.within ref.gamma2 t ∧ weight hRef ≤ ref.omega) := by
      constructor
      · rintro ⟨hCheck,hWt⟩
        obtain ⟨hz',hr',ht'⟩ := hNorm.mp hCheck
        exact ⟨hz',hr',ht',hSmall'.mp hWt⟩
      · rintro ⟨hz',hr',ht',hWt⟩
        exact ⟨hNorm.mpr ⟨hz',hr',ht'⟩,hSmall'.mpr hWt⟩
    change _ ∧ (∀ bytes, attempt ref (bvals commitment) zRef r t hRef = .accepted bytes → _)
    by_cases hYes : flag.val = 0 ∧ decide (total > p.omega) = false
    · have hOk : attempt ref (bvals commitment) zRef r t hRef =
          .accepted (Fips204.sigEncode ref (bvals commitment) zRef hRef) := ite_eq_left (hDecision.mp hYes)
      rw [hOk]
      simp only [hYes]
      constructor
      · rfl
      · intro bytes hBytes
        have he := Fips204.Attempt.accepted.inj hBytes
        subst bytes
        have hzFit : FitsCoefficients z p.l.val p.z_width.val p.gamma1.val := by
          rw [hL,hZ,hG1]
          exact responses_fit z ref.l ref.zWidth ref.gamma1 ref.beta hFitZ
            (fun i hi => (hResp i (by omega)).1) ((vector_within z _ _ (by omega)).mp ((hNorm.mp hYes.1).1))
        rw [hCommitBytes]
        exact encode_candidate p ref hp commit z h sig (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hLen hzFit (by rw [hK]; exact binary_hints h _ _ cHat s w hBits)
          (by rw [hK,hOmega]; exact hSmall'.mp hYes.2)
    · have hRetry : attempt ref (bvals commitment) zRef r t hRef = .retry :=
        ite_eq_right (fun h => hYes (hDecision.mpr h))
      rw [hRetry,ite_eq_right hYes]
      simp [verdictBytes]

end qum.mldsa
