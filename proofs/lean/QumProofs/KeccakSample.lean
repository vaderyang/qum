import QumProofs.Kpke
import QumProofs.Keccak
import QumProofs.KeccakBytes
import QumProofs.ExecPrims
open Aeneas Aeneas.Std Result

namespace qum.keccak

def nextAccepted (s : Fips202.State) (xs : List Nat) :=
  (Spec.triples (Fips202.rateBytes s 168)).foldl Spec.sampleStep xs

/-- A finite witness about the specification stream only. Each block contributes
    56 complete three-byte draws. There is no fuel argument in the Rust code. -/
def Fills : Nat → Fips202.State → List Nat → Prop
  | 0, _, _ => False
  | fuel+1, s, acc =>
    let next := nextAccepted s acc
    next.length = 256 ∨ Fills fuel (Fips202.keccakF1600 s) next

private theorem next_bounded (s : Fips202.State) (xs : List Nat)
    (h : ∀ x ∈ xs, x < 3329) : ∀ x ∈ nextAccepted s xs, x < 3329 := by
  unfold nextAccepted
  generalize Spec.triples (Fips202.rateBytes s 168) = triples
  induction triples generalizing xs with
  | nil => exact h
  | cons t rest ih =>
    apply ih
    rcases t with ⟨u,v,w⟩
    rw [sampleStep_eq]
    dsimp only
    split_ifs <;> simp_all <;> grind

theorem sample_loop_spec (fuel : Nat) (state : State) (a : Array U16 256#usize) (n : Usize)
    (hn : n.val ≤ 256) (hb : ∀ x ∈ accepted a n.val, x < 3329)
    (h : Fills fuel (lanes state) (accepted a n.val)) :
    sample_ntt_loop state a n ⦃ _ out => ntt.Wf out ∧
      ntt.toPoly out = (Spec.Exec.sampleBlocks (lanes state) (accepted a n.val)).map (fun x : Nat => (x : Spec.Zq)) ⦄ := by
  induction fuel generalizing state a n with
  | zero => exact h.elim
  | succ fuel ih =>
    unfold sample_ntt_loop
    step as ⟨s, back, hs, hback⟩
    step with squeeze_block_spec state s (by scalar_tac) as ⟨block, hlen, hbytes⟩
    step as ⟨ss, hss⟩
    step with rej_sample_spec a n ss hn (by scalar_tac) as ⟨n1, a1, hn1, ha1⟩
    step
    step with wipe_bytes_spec
    have hslen : s.length = 168 := by rw [Slice.length, hs, Array.length_eq]; rfl
    have bytes : bvals ss = Fips202.rateBytes (lanes state) 168 := by
      rw [hss, bvals_to_slice, hback, abytes_from_slice _ _ (by change block.length = 168; omega),
        hbytes, hslen]
    have hnext : accepted a1 n1.val = nextAccepted (lanes state) (accepted a n.val) := by
      simpa [bytes, nextAccepted] using ha1
    have hlength : (nextAccepted (lanes state) (accepted a n.val)).length = n1.val := by
      rw [← hnext, accepted_length _ _ hn1]
    have hbound := next_bounded (lanes state) (accepted a n.val) hb
    rw [Spec.Exec.sampleBlocks.eq_1]
    change (if n1 = ntt.N then _ else _) ⦃ _ out => ntt.Wf out ∧ ntt.toPoly out =
      (if (nextAccepted (lanes state) (accepted a n.val)).length = 256 then
       nextAccepted (lanes state) (accepted a n.val)
       else Spec.Exec.sampleBlocks (Fips202.keccakF1600 (lanes state)) (nextAccepted (lanes state) (accepted a n.val))).map (fun x : Nat => (x : Spec.Zq)) ⦄
    rw [hlength]
    by_cases full : n1.val = 256
    · have eqN : n1 = ntt.N := UScalar.eq_of_val_eq (by simpa [ntt.N] using full)
      rw [ite_eq_left eqN, ite_eq_left full, WP.spec_ok, ← hnext, full]
      rw [← hnext, full] at hbound
      have e : accepted a1 256 = a1.val.map (·.val) := by
        simp [accepted, List.take_of_length_le (le_of_eq (ntt.length_val a1))]
      rw [e] at hbound ⊢
      exact ⟨fun x hx => hbound x.val (List.mem_map.mpr ⟨x, hx, rfl⟩),
        by simp [ntt.toPoly, Function.comp_def]⟩
    · have ne : n1 ≠ ntt.N := by intro eqN; apply full; rw [eqN]; simp [ntt.N]
      simp only [ite_eq_right ne, ite_eq_right full]
      step with keccak_f1600_spec state as ⟨state1, hs1⟩
      step with ih state1 a1 n1 hn1 (by rwa [hnext]) (by
        rw [hs1, hnext]
        exact h.resolve_left (by simpa [hlength] using full)) as ⟨_, out, hw, ho⟩
      exact ⟨hw, by rw [hs1, hnext] at ho; exact ho⟩

end qum.keccak
