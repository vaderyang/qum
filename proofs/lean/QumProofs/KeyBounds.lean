import QumProofs.HeaderBounds
import QumProofs.KeyFiles
import QumProofs.EnvelopeSpec
open Aeneas Aeneas.Std Result

namespace qum.keys.wire

def keyAlgorithmValue : Algorithm → QumV3.KeyAlgorithm
  | .XWing => .xwing | .MlKem1024 => .mlkem1024
  | .MlDsa65 => .mldsa65 | .MlDsa87 => .mldsa87
  | .SlhDsaShake128s => .slhdsaShake128s | .SlhDsaShake192s => .slhdsaShake192s
  | .SlhDsaShake256s => .slhdsaShake256s | .MlDsa87SlhDsaShake256s => .mldsa87SlhDsaShake256s

private theorem decoded_id (n : U16) :
    Algorithm.from_id n ⦃ r => ∀ alg, r = some alg → (keyAlgorithmValue alg).id = n.val ⦄ := by
  unfold Algorithm.from_id
  split <;> simp [keyAlgorithmValue,QumV3.KeyAlgorithm.id] <;> rfl

private theorem seed_width (a : Algorithm) :
    Algorithm.seed_len a ⦃ n => n.val = (keyAlgorithmValue a).seedLen ∧ n.val ≤ 128 ⦄ := by
  cases a <;> simp only [Algorithm.seed_len, MAX_SEED_LEN, ML_DSA_SEED_LEN, COMPOSITE_SLH,
    slhdsa.ParameterSet.seed_len, slhdsa.ParameterSet.params, bind_ok, WP.spec_ok]
  all_goals try decide
  all_goals
    step*
    simp_all [keyAlgorithmValue, QumV3.KeyAlgorithm.seedLen]

theorem public_key_width (a : Algorithm) :
    Algorithm.public_len a ⦃ n => n.val = (keyAlgorithmValue a).publicLen ∧ n.val ≤ 2656 ⦄ := by
  cases a <;> simp only [Algorithm.public_len, hybrid.PUBLIC_KEY_LEN, mlkem.EK_LEN, mlkem1024.EK_LEN,
    mlkem1024.DK_PKE_LEN, mlkem1024.K, COMPOSITE_ML, COMPOSITE_SLH,
    mldsa.ParameterSet.public_key_len, mldsa.ParameterSet.params,
    slhdsa.ParameterSet.public_key_len, slhdsa.ParameterSet.params, bind_ok]
  all_goals
    step*
    simp_all [keyAlgorithmValue, QumV3.KeyAlgorithm.publicLen]

theorem signature_width (a : Algorithm) :
    Algorithm.signature_len a ⦃ n => n.map UScalar.val = QumV3.sigWidth (keyAlgorithmValue a).id ⦄ := by
  cases a <;> simp only [Algorithm.signature_len, Algorithm.signing_profile,
    SigningProfile.signature_len, COMPOSITE_ML, COMPOSITE_SLH,
    mldsa.ParameterSet.signature_len, mldsa.ParameterSet.params,
    slhdsa.ParameterSet.signature_len, slhdsa.ParameterSet.params, slhdsa.Params.signature_len,
    slhdsa.Params.fors_sig_len, slhdsa.Params.xmss_sig_len, slhdsa.Params.wots_len, bind_ok, WP.spec_ok]
  all_goals try rfl
  all_goals
    step*
    simp_all [keyAlgorithmValue, QumV3.KeyAlgorithm.id, QumV3.sigWidth]

def admittedSecret (file : Slice U8) (alg : Algorithm) (p : Protection) : Prop :=
  file.val.take 4 = SECRET_MAGIC.to_slice.val ∧ twoAt file 4 = (keyAlgorithmValue alg).id ∧
  twoAt file 6 = 1 ∧ fourAt file 8 = 19 ∧ fourAt file 12 = p.memory_kib.val ∧
  fourAt file 16 = p.passes.val ∧ fourAt file 20 = p.lanes.val ∧
  (protectionValue p).valid = true ∧ file.length = 52 + (keyAlgorithmValue alg).seedLen + 16

/-- Every QSK passed on to the KDF has the exact magic, algorithm, suite, version,
    byte length and resource parameters read from its actual serialized fields. -/
theorem secret_parameters_admitted (file : Slice U8) :
    secret_parameters file ⦃ r => match r with
      | .Ok (alg,p) => admittedSecret file alg p
      | .Err e => e = .InvalidKey ⦄ := by
  unfold secret_parameters
  dsimp only
  split
  · simp only [WP.spec_ok]
  · have hf : 52 ≤ file.length := by simp only [SECRET_HEADER_LEN] at *; scalar_tac
    step as ⟨s,hs,hl⟩
    simp only [lift,bind_ok]
    step with bytes_eq_spec s SECRET_MAGIC.to_slice (by scalar_tac) as ⟨magic,hm⟩
    split
    · step with two_at_spec file 6#usize (by scalar_tac) as ⟨suite,hSuite⟩
      split
      · simp only [WP.spec_ok]
      · step with four_at_spec file 8#usize (by scalar_tac) as ⟨ver,hVer⟩
        split
        · simp only [WP.spec_ok]
        · step with two_at_spec file 4#usize (by scalar_tac) as ⟨id,hId⟩
          step with decoded_id id as ⟨o,ho⟩
          split
          · simp only [WP.spec_ok]
          · rename_i alg
            step with four_at_spec file 12#usize (by scalar_tac) as ⟨mem,hMem⟩
            step with four_at_spec file 16#usize (by scalar_tac) as ⟨passes,hPasses⟩
            step with four_at_spec file 20#usize (by scalar_tac) as ⟨lanes,hLanes⟩
            step with protection_spec as ⟨good,hGood⟩
            split
            · step with seed_width alg as ⟨width,hWidth,hBound⟩
              simp only [SECRET_HEADER_LEN]
              step as ⟨n,hn⟩
              step as ⟨m,hM⟩
              split
              · simp only [WP.spec_ok]
              · simp only [WP.spec_ok,admittedSecret]
                have hS : suite.val = 1 := by simpa using ‹¬ (suite != 1#u16) = true›
                have hV : ver.val = 19 := by simpa using ‹¬ (ver != 19#u32) = true›
                have hEq : file.length = m.val := by simpa using ‹¬ (file.len != m) = true›
                refine ⟨?_,hId.symm.trans (ho _ rfl).symm,hSuite.symm.trans hS,hVer.symm.trans hV,
                  hMem.symm,hPasses.symm,hLanes.symm,?_,?_⟩
                · simpa [hs] using hm.mp ‹magic = true›
                · exact hGood.symm.trans ‹good = true›
                · scalar_tac
            · simp only [WP.spec_ok]
    · simp only [WP.spec_ok]



private theorem decoded_own_id (n : U16) (alg : Algorithm) (h : n.val = (keyAlgorithmValue alg).id) :
    Algorithm.from_id n = ok (some alg) := by
  let id := U16.ofNat (keyAlgorithmValue alg).id (by cases alg <;> decide)
  have eq : n = id := UScalar.eq_of_val_eq h
  rw [eq]
  cases alg <;> rfl

/-- The converse: every admitted byte layout reaches the KDF with precisely the
    advertised algorithm and checked costs. No payload-authentication premise is needed. -/
theorem secret_parameters_of_admitted (file : Slice U8) (alg : Algorithm) (p : Protection)
    (h : admittedSecret file alg p) : secret_parameters file ⦃ r => r = .Ok (alg,p) ⦄ := by
  obtain ⟨hMagic,hId,hSuite,hVer,hMem,hPasses,hLanes,hValid,hLength⟩ := h
  have hMin : 52 ≤ file.length := by omega
  have fit : ¬file.len < SECRET_HEADER_LEN := by simp only [SECRET_HEADER_LEN]; scalar_tac
  unfold secret_parameters
  dsimp only
  simp only [fit,ite_false]
  step as ⟨s,hs,hl⟩
  simp only [lift,bind_ok]
  step with bytes_eq_spec s SECRET_MAGIC.to_slice (by scalar_tac) as ⟨magic,hm⟩
  have hSame : magic = true := hm.mpr (by simpa [hs] using hMagic)
  simp only [hSame,ite_true]
  step with two_at_spec file 6#usize (by scalar_tac) as ⟨suite,hS⟩
  have hsuite : suite = 1#u16 := UScalar.eq_of_val_eq (hS.trans hSuite)
  simp [hsuite]
  step with four_at_spec file 8#usize (by scalar_tac) as ⟨ver,hV⟩
  have hver : ver = 19#u32 := UScalar.eq_of_val_eq (hV.trans hVer)
  simp [hver]
  step with two_at_spec file 4#usize (by scalar_tac) as ⟨id,hI⟩
  simp only [decoded_own_id id alg (hI.trans hId),bind_ok]
  step with four_at_spec file 12#usize (by scalar_tac) as ⟨m,hm⟩
  step with four_at_spec file 16#usize (by scalar_tac) as ⟨t,ht⟩
  step with four_at_spec file 20#usize (by scalar_tac) as ⟨l,hl⟩
  have em : m = p.memory_kib := UScalar.eq_of_val_eq (hm.trans hMem)
  have et : t = p.passes := UScalar.eq_of_val_eq (ht.trans hPasses)
  have el : l = p.lanes := UScalar.eq_of_val_eq (hl.trans hLanes)
  subst m t l
  step with protection_spec as ⟨good,hg⟩
  simp only [hg,hValid,ite_true]
  step with seed_width alg as ⟨w,hw,hb⟩
  simp only [SECRET_HEADER_LEN]
  step as ⟨n,hn⟩
  step as ⟨m,hm⟩
  have hFinal : file.val.length = m.val := by scalar_tac
  simp [hFinal]

end qum.keys.wire
