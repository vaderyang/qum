import QumProofs.KeccakPrims
open Aeneas Aeneas.Std Result

/-! The standalone ML-KEM-1024 API. The parameterized K-PKE proofs use the
same primitive contract for both parameter sets. For the executable FIPS 202
primitives use `exec_primsOK live`, where `live` is SampleNTT termination. -/

namespace qum

/-- ML-KEM.KeyGen_internal (Algorithm 16). -/
@[step]
theorem mlkem1024_keygen_internal_spec (P : Spec.Prims) (hP : PrimsOK P) (d z : Array U8 32#usize) :
    mlkem1024.keygen_internal d z ⦃ ek dk =>
      (abytes ek, abytes dk) = Spec.keyGenInternalFor .mlkem1024 P (abytes d) (abytes z) ⦄ := by
  unfold mlkem1024.keygen_internal
  exact keygen_internal_spec_for .mlkem1024 P hP d z

/-- ML-KEM.Encaps_internal (Algorithm 17) with the check of §7.2. -/
@[step]
theorem mlkem1024_encaps_internal_spec (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 1568#usize)
    (m : Array U8 32#usize) :
    mlkem1024.encaps_internal ek m ⦃ r =>
      ResRel (fun kc => (abytes kc.1, abytes kc.2)) (Spec.encapsInternalFor .mlkem1024 P (abytes ek) (abytes m)) r ⦄ := by
  unfold mlkem1024.encaps_internal
  have h : kpke.encaps_internal_for 4#usize 11#u32 5#u32 1536#usize 1568#usize ek m ⦃ o =>
      o.map (fun (key, ct) => (abytes key, abytes ct)) =
        Spec.encapsInternalFor .mlkem1024 P (abytes ek) (abytes m) ⦄ :=
    encaps_internal_spec_for .mlkem1024 P hP ek m
  step with h as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; rw [← ho]; rfl
  | some kc => simp only [WP.spec_ok]; rw [← ho]; rfl

/-- ML-KEM.Decaps (Algorithm 21) with the check of §7.3. -/
@[step]
theorem mlkem1024_decaps_spec (P : Spec.Prims) (hP : PrimsOK P) (dk : Array U8 3168#usize)
    (ct : Array U8 1568#usize) :
    mlkem1024.decaps dk ct ⦃ r => ResRel abytes (Spec.decapsInternalFor .mlkem1024 P (abytes dk) (abytes ct)) r ⦄ := by
  unfold mlkem1024.decaps
  have h : kpke.decaps_internal_for 4#usize 11#u32 5#u32 1568#usize 1536#usize 1600#usize dk ct ⦃ o =>
      o.map abytes = Spec.decapsInternalFor .mlkem1024 P (abytes dk) (abytes ct) ⦄ :=
    decaps_internal_spec_for .mlkem1024 P hP dk ct
  step with h as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; rw [← ho]; rfl
  | some k => simp only [WP.spec_ok]; rw [← ho]; rfl

/-- ML-KEM.KeyGen (Algorithm 19): for whatever 64 bytes d ‖ z the RNG supplies,
    the keys are KeyGen_internal(d, z); an RNG failure gives the error `Rng`. -/
theorem mlkem1024_keygen_spec (P : Spec.Prims) (hP : PrimsOK P) (success : Bool) (seed : Array U8 64#usize)
    (ho : primitives.random_fill (Array.repeat 64#usize 0#u8) = ok (success, seed)) :
    mlkem1024.keygen ⦃ r => match success with
      | false => r = core.result.Result.Err Error.Rng
      | true => ∃ ek dk, r = core.result.Result.Ok (ek, dk) ∧
          (abytes ek, abytes dk) =
            Spec.keyGenInternalFor .mlkem1024 P (Spec.chunk (abytes seed) 0 32) (Spec.chunk (abytes seed) 32 32) ⦄ := by
  unfold mlkem1024.keygen
  simp only [ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · step*
  · step*
    have hd := copy_chunk seed s s1 s2 0 32 s_post s1_post s2_post s1_post1 rfl
    have hz := copy_chunk seed s3 s4 s5 32 64 s3_post s4_post s5_post s4_post1 rfl
    rw [← to_slice_mut_back_post] at hd
    rw [← to_slice_mut_back1_post] at hz
    change _ = Spec.chunk (abytes seed) 0 32 at hd
    change _ = Spec.chunk (abytes seed) 32 32 at hz
    refine ⟨out.1, out.2, rfl, ?_⟩
    rw [← hd, ← hz]
    exact out_post

/-- ML-KEM.Encaps (Algorithm 20): for whatever m the RNG supplies, the result is
    Encaps_internal(ek, m); an RNG failure gives the error `Rng`. -/
theorem mlkem1024_encaps_spec (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 1568#usize)
    (success : Bool) (m : Array U8 32#usize)
    (ho : primitives.random_fill (Array.repeat 32#usize 0#u8) = ok (success, m)) :
    mlkem1024.encaps ek ⦃ r => match success with
      | false => r = core.result.Result.Err Error.Rng
      | true => ResRel (fun (kc : Array U8 32#usize × Array U8 1568#usize) => (abytes kc.1, abytes kc.2))
          (Spec.encapsInternalFor .mlkem1024 P (abytes ek) (abytes m)) r ⦄ := by
  unfold mlkem1024.encaps
  simp only [ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

end qum
