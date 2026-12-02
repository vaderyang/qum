import QumProofs.MldsaSignIteration

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Canonical toPoly)
open qum.mldsa.sampling (matrixPrefix takeMapped)

private theorem decoded_polynomial_rows (v : PolyVector) (rows width upper : Nat)
    (hRows : rows ≤ 8) (f : Nat → List Nat)
    (hView : (takeMapped toPoly v rows).toArray = (List.range' 0 rows).toArray.map
      (fun i => Fips204.bitUnpack width upper (f i))) :
    ∀ i < rows, Canonical v.val[i]! := by
  intro i hi
  have he := vector_get toPoly v rows i hi hRows
  rw [hView,map_get _ _ _ (by simpa using hi)] at he
  apply canonical_of_poly
  rw [← he]
  exact signed_poly_canonical _ _ _

private theorem decoded_canonical (p : Fips204.Params) (s : SecretPolys) (sk : List Nat)
    (hk : p.k ≤ 8) (hl : p.l ≤ 8)
    (h1 : (takeMapped toPoly s.s1 p.l).toArray = (Fips204.skDecode p sk).s1)
    (h2 : (takeMapped toPoly s.s2 p.k).toArray = (Fips204.skDecode p sk).s2)
    (h0 : (takeMapped toPoly s.t0 p.k).toArray = (Fips204.skDecode p sk).t0) :
    (∀ i < p.l, Canonical s.s1.val[i]!) ∧
      (∀ i < p.k, Canonical s.s2.val[i]!) ∧ (∀ i < p.k, Canonical s.t0.val[i]!) := by
  refine ⟨?_,?_,?_⟩
  · apply decoded_polynomial_rows _ _ p.etaWidth p.eta hl (fun i =>
      Fips204.block sk (128+32*p.etaWidth*i) (32*p.etaWidth))
    simpa only [Fips204.skDecode,List.range_eq_range'] using h1
  · intro i hi
    have he := vector_get toPoly s.s2 p.k i hi hk
    rw [h2,Fips204.skDecode,map_get _ _ _ (by simpa using hi)] at he
    apply canonical_of_poly
    rw [← he]
    exact signed_poly_canonical _ _ _
  · apply decoded_polynomial_rows _ _ 13 4096 hk (fun i =>
      Fips204.block sk (128+32*p.etaWidth*(p.l+p.k)+416*i) 416)
    simpa only [Fips204.skDecode,List.range_eq_range'] using h0

@[step] private theorem wipe_secret_result (s : SecretPolys) :
    wipe_secret_polys s ⦃ _ => True ⦄ := by
  unfold wipe_secret_polys
  step*

private theorem sk_fields (v : Slice U8) (k : Slice U8)
    (l r : Nat) (h : k.val = v.val.slice l r) :
    bvals k = Fips204.block (bvals v) l (r-l) := by
  simp [bvals,h,Fips204.block,List.slice,List.map_take,List.map_drop]

private theorem sign_core_raw (set : ParameterSet) (sk message ctx : Slice U8)
    (rnd : Array U8 32#usize) (sig : Slice U8) (hCtx : bvals ctx = [])
    (hSk : sk.length = set.toFips204.params.skLen) (hSig : sig.length = set.toFips204.params.sigLen) :
    sign_core set sk message false ctx rnd sig ⦃ status out =>
      SignResult sig (Fips204.signInternal set.toFips204 (bvals sk) (bvals message) (abytes rnd)) status out ⦄ := by
  let ref := set.toFips204.params
  let key := Fips204.skDecode ref (bvals sk)
  have hk : ref.k ≤ 8 := by cases set <;> decide
  have hl : ref.l ≤ 7 := by cases set <;> decide
  have hl0 : 0 < ref.l := by cases set <;> decide
  have hEta : ref.eta ≤ 4 := by cases set <;> decide
  have hW : 1 ≤ ref.etaWidth ∧ ref.etaWidth ≤ 20 := by cases set <;> decide
  have h128 : 128 ≤ sk.length := by rw [hSk]; cases set <;> decide
  have hCtxLen : ctx.length = 0 := by rw [← bvals_length,hCtx]; rfl
  have hRef (a : Fips204.Matrix) : Fips204.expandA ref key.rho = some a →
      Fips204.signInternal set.toFips204 (bvals sk) (bvals message) (abytes rnd) =
        let mu := Fips202.shake256 (key.tr ++ bvals message) 64
        let rho := Fips202.shake256 (key.key ++ abytes rnd ++ mu) 64
        Fips204.signLoop (Fips204.signIteration ref ⟨a,mu,rho,key.s1.map Fips204.ntt,
          key.s2.map Fips204.ntt,key.t0.map Fips204.ntt⟩) ref.l Fips204.signAttempts 0 := by
    intro he
    unfold Fips204.signInternal
    simp only [bvals_length,hSk,abytes_length,bne_self_eq_false,Bool.false_or,↓reduceIte]
    change (do let m ← Fips204.expandA ref key.rho; _) = _
    rw [he]
    rfl
  have hNone : Fips204.expandA ref key.rho = none →
      Fips204.signInternal set.toFips204 (bvals sk) (bvals message) (abytes rnd) = none := by
    intro he
    unfold Fips204.signInternal
    simp only [bvals_length,hSk,abytes_length,bne_self_eq_false,Bool.false_or,↓reduceIte]
    change (do let m ← Fips204.expandA ref key.rho; _) = _
    rw [he]
    rfl
  unfold sign_core
  dsimp only
  step as ⟨skLen,hSkLen⟩
  simp only [show sk.len = skLen by scalar_tac,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  step as ⟨sigLen,hSigLen⟩
  simp only [show sig.len = sigLen by scalar_tac,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  step as ⟨p,hp⟩
  have hK : p.k.val = ref.k := hp.1
  have hL : p.l.val = ref.l := hp.2.1
  step as ⟨rho,hRho,hRhoLen⟩
  have hr : bvals rho = key.rho := by
    simp [key,Fips204.skDecode,bvals,hRho,List.slice,List.map_take]
  simp only [primitives.declassify,bind_ok]
  step with sampling.expand_a_spec p ref hp rho _ hRhoLen hk hl as ⟨pass,a,hA⟩
  by_cases hPass : pass = true
  · have hA' : Fips204.expandA ref key.rho = some (matrixPrefix a ref.l ref.k).toArray := by
      simpa only [hPass,↓reduceIte,hK,hL,hr] using hA.symm
    rw [hRef _ hA']
    simp only [hPass,↓reduceIte]
    have ha := sampled_matrix_canonical ref key.rho a hk hl hA'
    step with sk_decode_spec p ref hp sk _ hk hl hEta hW hSk as ⟨s,hS1,hS2,hT0⟩
    obtain ⟨h1,h2,h0⟩ := decoded_canonical ref s (bvals sk) hk (by omega) hS1 hS2 hT0
    step with ntt_vector_spec s.s1 p.l (by omega) (by rw [hL]; exact h1) as ⟨s1,hS1Hat⟩
    step with ntt_vector_spec s.s2 p.k (by omega) (by rw [hK]; exact h2) as ⟨s2,hS2Hat⟩
    step with ntt_vector_spec s.t0 p.k (by omega) (by rw [hK]; exact h0) as ⟨t0,hT0Hat⟩
    have hs1 : (takeMapped toPoly s1 ref.l).toArray = key.s1.map Fips204.ntt := by
      rw [← hS1]
      exact vector_ntt_view _ _ _ (by omega) (fun i hi => (hS1Hat i (by omega)).2)
    have hs2 : (takeMapped toPoly s2 ref.k).toArray = key.s2.map Fips204.ntt := by
      rw [← hS2]
      exact vector_ntt_view _ _ _ hk (fun i hi => (hS2Hat i (by omega)).2)
    have ht0 : (takeMapped toPoly t0 ref.k).toArray = key.t0.map Fips204.ntt := by
      rw [← hT0]
      exact vector_ntt_view _ _ _ hk (fun i hi => (hT0Hat i (by omega)).2)
    step as ⟨tr,hTr,hTrLen⟩
    have hTrack : bvals tr = key.tr := sk_fields sk tr 64 128 hTr
    step with message_hash_spec tr false ctx message _ hTrLen (by omega) as ⟨mu,hMu⟩
    have hm : abytes mu = Fips202.shake256 (key.tr ++ bvals message) 64 := by
      simpa [hTrack,hCtx] using hMu
    step as ⟨k,hKey,hKeyLen⟩
    have hPrivate : bvals k = key.key := sk_fields sk k 32 64 hKey
    step with private_seed_spec k rnd mu _ hKeyLen as ⟨seed,hSeed⟩
    let sh : SecretPolys := ⟨s1,s2,t0⟩
    let refState := signingState ref a sh mu seed
    have hState : refState = ⟨(matrixPrefix a ref.l ref.k).toArray,
        Fips202.shake256 (key.tr ++ bvals message) 64,
        Fips202.shake256 (key.key ++ abytes rnd ++ Fips202.shake256 (key.tr ++ bvals message) 64) 64,
        key.s1.map Fips204.ntt,key.s2.map Fips204.ntt,key.t0.map Fips204.ntt⟩ := by
      unfold refState signingState
      dsimp only [sh]
      rw [hSeed,hm,hPrivate,hs1,hs2,ht0]
    have hStep := sign_iteration_spec set.toFips204 p hp a sh mu seed sig hSig ha
      (fun i hi => (hS1Hat i (by rw [hL]; exact hi)).1) (fun i hi => (hS2Hat i (by rw [hK]; exact hi)).1)
      (fun i hi => (hT0Hat i (by rw [hK]; exact hi)).1)
    step with sign_loop_spec p a sh mu seed sig (by omega) (by omega) (by omega)
      (Fips204.signIteration ref refState) hStep as ⟨status,out,hOut⟩
    step as ⟨pair,_,_⟩
    obtain ⟨seedScratch,_⟩ := pair
    step
    step as ⟨pair,_,_⟩
    obtain ⟨muScratch,_⟩ := pair
    step*
  · have hf : pass = false := Bool.eq_false_iff.mpr hPass
    have he : Fips204.expandA ref key.rho = none := by simpa only [hf,Bool.false_eq_true,↓reduceIte,hr] using hA.symm
    rw [hNone he]
    simp [hf,SignResult]

/-- Algorithm 7 agrees byte for byte with the bounded FIPS 204 specification.
    Length failures leave the output buffer intact and report `InvalidLength`. -/
theorem sign_internal_spec (set : ParameterSet) (sk message : Slice U8) (rnd : Array U8 32#usize) (sig : Slice U8) :
    sign_internal set sk message rnd sig ⦃ status out =>
      if sk.length ≠ set.toFips204.params.skLen ∨ sig.length ≠ set.toFips204.params.sigLen then
        status = .Err .InvalidLength ∧ out = sig
      else SignResult sig (Fips204.signInternal set.toFips204 (bvals sk) (bvals message) (abytes rnd)) status out ⦄ := by
  by_cases h : sk.length ≠ set.toFips204.params.skLen ∨ sig.length ≠ set.toFips204.params.sigLen
  · simp only [h,↓reduceIte]
    exact sign_internal_invalid_length set sk message sig rnd h
  · simp only [h,↓reduceIte]
    have he : sk.length = set.toFips204.params.skLen ∧ sig.length = set.toFips204.params.sigLen := by tauto
    unfold sign_internal
    step as ⟨ctx,hCtx⟩
    have hCtx' : bvals ctx = [] := by rw [hCtx,bvals_to_slice]; rfl
    exact sign_core_raw set sk message ctx rnd sig hCtx' he.1 he.2

end qum.mldsa
