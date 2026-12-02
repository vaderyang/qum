import Qum.Funs
import QumProofs.Fips204

open Aeneas Aeneas.Std Result

namespace qum.mldsa

private abbrev RPoly := Array U32 256#usize
private abbrev RVector := Array RPoly 8#usize
private abbrev RMatrix := Array (Array RPoly 7#usize) 8#usize
private abbrev RHints := Array (Array U8 256#usize) 8#usize

private theorem wipe_vector_loop_ok (v : RVector) (i : Usize) :
    wipe_vector_loop v i ⦃ _ => True ⦄ := by
  unfold wipe_vector_loop
  split
  · rename_i h
    simp only [MAX_K] at h
    step*
    simp only [primitives.wipe_dsa_poly]
    step*
  · simp
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

@[step] private theorem wipe_vector_ok (v : RVector) : wipe_vector v ⦃ _ => True ⦄ := by
  exact wipe_vector_loop_ok v 0#usize

private theorem wipe_hints_loop_ok (h : RHints) (i : Usize) :
    wipe_hints_loop h i ⦃ _ => True ⦄ := by
  unfold wipe_hints_loop
  split
  · rename_i hh
    simp only [MAX_K] at hh
    step*
    simp only [primitives.wipe_bytes]
    step*
  · simp
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

@[step] private theorem wipe_hints_ok (h : RHints) : wipe_hints h ⦃ _ => True ⦄ := by
  exact wipe_hints_loop_ok h 0#usize

@[step] private theorem wipe_candidate_ok (c : Candidate) :
    wipe_candidate c ⦃ _ => True ⦄ := by
  unfold wipe_candidate
  step*
  simp only [primitives.wipe_bytes]
  step*

/-- The release of already accepted hint bytes does not change the data. -/
private theorem declassify_hints_spec (k : Usize) (c : Candidate) (row : Usize)
    (hk : k.val ≤ 8) : sign_loop_loop0_loop0 k c row ⦃ out => out = c ⦄ := by
  unfold sign_loop_loop0_loop0
  split
  · step*
    simp only [primitives.declassify]
    step*
  · simp
termination_by k.val - row.val
decreasing_by scalar_decr_tac

def encodeAccepted (p : Params) (c : Candidate) (sig : Slice U8) : Result (Slice U8) := do
  let commitment ← core.slice.index.SliceIndexRangeToUsizeSlice.index
    { «end» := p.commitment_len } c.commitment.to_slice
  codec.sig_encode p commitment c.z c.h sig

def verdictBytes (outcome : Fips204.Attempt) : U8 × U8 :=
  match outcome with
  | .retry => (0#u8, 0#u8)
  | .exhausted => (0#u8, 1#u8)
  | .accepted _ => (1#u8, 0#u8)

/-- Contract needed of a signing iteration and its acceptance encoder.
    The two bytes describe a retry, a sampler exhaustion or an accepted signature. -/
def SignIterationMatches (p : Params) (a : RMatrix) (s : SecretPolys) (mu seed : Array U8 64#usize)
    (specStep : Nat → Fips204.Attempt) (sig : Slice U8) : Prop :=
  ∀ (nonce : Usize) (c : Candidate), nonce.val < Fips204.signAttempts * p.l.val →
    sign_iteration p a s mu seed nonce c ⦃ verdict next =>
      (verdict.val[0]!, verdict.val[1]!) = verdictBytes (specStep nonce.val) ∧
      ∀ bytes, specStep nonce.val = .accepted bytes →
        encodeAccepted p next sig ⦃ out => out.val.map (·.val) = bytes ⦄ ⦄

def SignResult (sig : Slice U8) (bytes : Option Fips204.Bytes)
    (status : core.result.Result Unit Error) (out : Slice U8) : Prop :=
  match bytes with
  | none => status = .Err .SamplingLimit ∧ out = sig
  | some bytes => status = .Ok () ∧ out.val.map (·.val) = bytes

private theorem sign_loop_from (p : Params) (a : RMatrix) (secret : SecretPolys)
    (mu seed : Array U8 64#usize) (sig : Slice U8) (iteration : Usize) (c : Candidate)
    (hk : p.k.val ≤ 8) (hl : 0 < p.l.val) (hl' : p.l.val ≤ 7)
    (specStep : Nat → Fips204.Attempt)
    (matchesStep : SignIterationMatches p a secret mu seed specStep sig) :
    sign_loop_loop0 p a secret mu seed sig iteration c ⦃ status out =>
      SignResult sig (Fips204.signLoop specStep p.l.val (Fips204.signAttempts - iteration.val)
        (iteration.val * p.l.val)) status out ⦄ := by
  unfold sign_loop_loop0
  split
  · rename_i h
    have hit : iteration.val < Fips204.signAttempts := by
      simpa [SIGN_ATTEMPTS, Fips204.signAttempts] using h
    have hmul := Nat.mul_le_mul (Nat.le_of_lt hit) hl'
    simp only [Fips204.signAttempts] at hmul
    have hnonce := Nat.mul_lt_mul_of_pos_right hit hl
    step
    step with matchesStep i c (by rwa [i_post]) as ⟨verdict, next, hv, he⟩
    step
    simp only [primitives.declassify, bind_ok]
    step as ⟨v0, hv0⟩
    have hv0' : v0 = (verdictBytes (specStep i.val)).1 := by
      rw [← hv, hv0]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]
    have hfuel : Fips204.signAttempts - iteration.val =
        Fips204.signAttempts - (iteration.val + 1) + 1 := by omega
    rw [← i_post, hfuel, Fips204.signLoop]
    cases hs : specStep i.val with
    | accepted bytes =>
      simp only [hv0', hs, verdictBytes, Prod.fst,
        show (1#u8 != 0#u8) = true by decide, ↓reduceIte]
      step with declassify_hints_spec p.k next 0#usize hk as ⟨next', hn⟩
      subst next'
      suffices (do
        let sig1 ← encodeAccepted p next sig
        let _ ← wipe_candidate next
        ok (core.result.Result.Ok (), sig1)) ⦃ status out => SignResult sig (some bytes) status out ⦄ by
          simpa only [encodeAccepted, Std.bind_assoc, bind_assoc_eq] using this
      step with he bytes hs as ⟨signature, hbytes⟩
      step
      simp [SignResult, hbytes]
    | exhausted =>
      simp only [hv0', hs, verdictBytes, Prod.fst,
        show (0#u8 != 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte]
      step
      step as ⟨v1, hv1⟩
      have hv1' : v1 = 1#u8 := by
        rw [hv1]
        have hv' := congrArg Prod.snd hv
        rw [hs] at hv'
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem, verdictBytes] using hv'
      simp [hv1', SignResult, WP.spec_ok, show (1#u8 != 0#u8) = true by decide]
    | retry =>
      simp only [hv0', hs, verdictBytes, Prod.fst,
        show (0#u8 != 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte]
      step
      step as ⟨v1, hv1⟩
      have hv1' : v1 = 0#u8 := by
        rw [hv1]
        have hv' := congrArg Prod.snd hv
        rw [hs] at hv'
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem, verdictBytes] using hv'
      simp only [hv1', show (0#u8 != 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte]
      step as ⟨iteration', hi'⟩
      step with sign_loop_from p a secret mu seed sig iteration' candidate2 hk hl hl' specStep
        matchesStep as ⟨status, out, ho⟩
      simpa only [hi', i_post, Nat.add_mul, Nat.one_mul] using ho
  · rename_i h
    have he : Fips204.signAttempts ≤ iteration.val := by
      simpa [SIGN_ATTEMPTS, Fips204.signAttempts] using h
    simp [Nat.sub_eq_zero_of_le he, Fips204.signLoop, SignResult]
termination_by Usize.max - iteration.val
decreasing_by scalar_decr_tac

/-- The bounded Rust rejection loop returns the same first accepted signature
    as the specification, provided the per-iteration refinement holds. -/
theorem sign_loop_spec (p : Params) (a : RMatrix) (s : SecretPolys) (mu seed : Array U8 64#usize)
    (sig : Slice U8) (hk : p.k.val ≤ 8) (hl : 0 < p.l.val) (hl' : p.l.val ≤ 7)
    (specStep : Nat → Fips204.Attempt) (h : SignIterationMatches p a s mu seed specStep sig) :
    sign_loop p a s mu seed sig ⦃ status out =>
      SignResult sig (Fips204.signLoop specStep p.l.val Fips204.signAttempts 0) status out ⦄ := by
  unfold sign_loop
  simpa using sign_loop_from p a s mu seed sig 0#usize _ hk hl hl' specStep h

end qum.mldsa

namespace Fips204

/-- If the sampler retries up to a successful iteration within the budget, the
    bounded specification gives that signature for every budget covering it. -/
theorem signLoop_of_acceptance (run : Nat → Attempt) (stride fuel nonce first : Nat)
    (signature : Bytes) (hf : first < fuel)
    (hbefore : ∀ j < first, run (nonce + j * stride) = .retry)
    (hfirst : run (nonce + first * stride) = .accepted signature) :
    signLoop run stride fuel nonce = some signature := by
  induction first generalizing fuel nonce with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      have he : run nonce = .accepted signature := by simpa using hfirst
      simp [signLoop, he]
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hr : run nonce = .retry := by simpa using hbefore 0 (by omega)
      simp only [signLoop, hr]
      apply ih f (nonce + stride) (by omega)
      · intro i hi
        have he := hbefore (i+1) (by omega)
        simpa [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he
      · simpa [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hfirst

end Fips204
