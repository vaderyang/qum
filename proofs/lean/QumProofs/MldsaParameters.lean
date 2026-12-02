import Qum.Funs
import QumProofs.Fips204Math

open Aeneas Aeneas.Std Result

namespace qum.mldsa

def ParameterSet.toFips204 : ParameterSet → Fips204.ParameterSet
  | .MlDsa44 => .mlDsa44
  | .MlDsa65 => .mlDsa65
  | .MlDsa87 => .mlDsa87

def Params.Matches (rust : Params) (spec : Fips204.Params) : Prop :=
  rust.k.val = spec.k ∧ rust.l.val = spec.l ∧ rust.eta.val = spec.eta ∧ rust.tau.val = spec.tau ∧
  rust.gamma1.val = spec.gamma1 ∧ rust.gamma2.val = spec.gamma2 ∧ rust.omega.val = spec.omega ∧
  rust.commitment_len.val = spec.cLen ∧ rust.eta_width.val = spec.etaWidth ∧
  rust.z_width.val = spec.zWidth ∧ rust.w1_width.val = spec.w1Width

@[step] theorem params_spec (p : ParameterSet) :
    p.params ⦃ out => out.Matches p.toFips204.params ⦄ := by
  cases p <;> unfold ParameterSet.params <;> step*
  all_goals
    simp_all [Params.Matches, ParameterSet.toFips204, Fips204.ParameterSet.params,
      Fips204.Params.etaWidth, Fips204.Params.zWidth, Fips204.Params.w1Width, Fips204.Params.cLen,
      Fips204.q, Fips204.bitlen, U32.size, U32.numBits, UScalarTy.numBits]

@[step] theorem public_key_len_spec (p : ParameterSet) :
    p.public_key_len ⦃ out => out.val = p.toFips204.params.pkLen ⦄ := by
  unfold ParameterSet.public_key_len
  step as ⟨params, hp⟩
  have h : params.k.val ≤ 8 := by rw [hp.1]; cases p <;> decide
  step*
  simp [Fips204.Params.pkLen, hp.1, *]
  omega

@[step] theorem secret_key_len_spec (p : ParameterSet) :
    p.secret_key_len ⦃ out => out.val = p.toFips204.params.skLen ⦄ := by
  unfold ParameterSet.secret_key_len
  cases p <;> unfold ParameterSet.params <;> step*
  all_goals simp_all [ParameterSet.toFips204, Fips204.ParameterSet.params,
    Fips204.Params.etaWidth, Fips204.Params.skLen, Fips204.bitlen]

@[step] theorem signature_len_spec (p : ParameterSet) :
    p.signature_len ⦃ out => out.val = p.toFips204.params.sigLen ⦄ := by
  unfold ParameterSet.signature_len
  cases p <;> unfold ParameterSet.params <;> step*
  all_goals simp_all [ParameterSet.toFips204, Fips204.ParameterSet.params,
    Fips204.Params.cLen, Fips204.Params.zWidth, Fips204.Params.sigLen, Fips204.bitlen]

theorem keygen_internal_invalid_length (p : ParameterSet) (xi : Array U8 32#usize) (pk sk : Slice U8)
    (h : pk.length ≠ p.toFips204.params.pkLen ∨ sk.length ≠ p.toFips204.params.skLen) :
    keygen_internal p xi pk sk ⦃ status outPk outSk =>
      status = .Err .InvalidLength ∧ outPk = pk ∧ outSk = sk ⦄ := by
  unfold keygen_internal
  step as ⟨pkLen, hpk⟩
  split
  · simp
  · rename_i hp
    step as ⟨skLen, hsk⟩
    split
    · simp
    · rename_i hs
      exfalso
      have he₁ : pk.length = pkLen.val := by scalar_tac
      have he₂ : sk.length = skLen.val := by scalar_tac
      exact h.elim (fun hn => hn (he₁.trans hpk)) (fun hn => hn (he₂.trans hsk))

theorem sign_internal_invalid_length (p : ParameterSet) (sk message sig : Slice U8) (rnd : Array U8 32#usize)
    (h : sk.length ≠ p.toFips204.params.skLen ∨ sig.length ≠ p.toFips204.params.sigLen) :
    sign_internal p sk message rnd sig ⦃ status out =>
      status = .Err .InvalidLength ∧ out = sig ⦄ := by
  unfold sign_internal
  step
  unfold sign_core
  step as ⟨skLen, hsk⟩
  split
  · simp
  · rename_i hs
    step as ⟨sigLen, hsig⟩
    split
    · simp
    · rename_i hi
      exfalso
      have he₁ : sk.length = skLen.val := by scalar_tac
      have he₂ : sig.length = sigLen.val := by scalar_tac
      exact h.elim (fun hn => hn (he₁.trans hsk)) (fun hn => hn (he₂.trans hsig))

/-- The public key and signature length check of FIPS 204 §3.6.2. -/
theorem verify_internal_invalid_length (p : ParameterSet) (pk message sig : Slice U8)
    (h : pk.length ≠ p.toFips204.params.pkLen ∨ sig.length ≠ p.toFips204.params.sigLen) :
    verify_internal p pk message sig ⦃ out => out = false ⦄ := by
  unfold verify_internal
  step
  unfold verify_core
  step as ⟨pkLen, hpk⟩
  split
  · simp
  · rename_i hp
    step as ⟨sigLen, hsig⟩
    split
    · simp
    · rename_i hs
      exfalso
      have he₁ : pk.length = pkLen.val := by scalar_tac
      have he₂ : sig.length = sigLen.val := by scalar_tac
      exact h.elim (fun hn => hn (he₁.trans hpk)) (fun hn => hn (he₂.trans hsig))

end qum.mldsa
