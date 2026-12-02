import QumProofs.XWing
import QumProofs.X25519Refinement
import QumProofs.KeccakSponge
import QumProofs.KeccakSample
import QumProofs.ExecPrims
open Aeneas Aeneas.Std Result

namespace qum.keccak

private theorem digest_back {n : Usize} (s out : Slice U8) (back : Slice U8 → Array U8 n)
    (hs : s.val = (Array.repeat n 0#u8).val) (hb : back = (Array.repeat n 0#u8).from_slice)
    (hl : out.length = s.length) :
    abytes (back out) = bvals out ∧ s.length = n.val := by
  have he : s.length = n.val := by rw [Slice.length, hs, Array.length_eq]
  rw [hb, abytes_from_slice _ _ (hl.trans he)]
  exact ⟨rfl, he⟩

@[step] theorem h_spec (input : Slice U8) :
    h input ⦃ out => abytes out = Fips202.sha3_256 (bvals input) ⦄ := by
  unfold h
  step*
  have e := digest_back _ _ _ s_post to_slice_mut_back_post s1_post
  rw [e.1, s1_post1, e.2]
  rfl

@[step] theorem sha3_512_spec (input : Slice U8) :
    sha3_512 input ⦃ out => abytes out = Fips202.sha3_512 (bvals input) ⦄ := by
  unfold sha3_512
  step*
  have e := digest_back _ _ _ s_post to_slice_mut_back_post s1_post
  rw [e.1, s1_post1, e.2]
  rfl

@[step] theorem shake256_spec (input out : Slice U8) :
    shake256 input out ⦃ s => s.length = out.length ∧
      bvals s = Fips202.shake256 (bvals input) out.length ⦄ := by
  exact sponge_spec input 136#usize 31#u8 out (by decide) (by decide)

@[step] theorem shake128_init_spec (input : Slice U8) :
    shake128_init (Array.repeat 25#usize 0#u64) input
      ⦃ a => lanes a = Fips202.absorb 168 0x1f (bvals input) ⦄ := by
  exact absorb_spec input 168#usize 31#u8 (by decide) (by decide)

@[step] theorem j_spec (input : Slice U8) :
    j input ⦃ out => abytes out = Fips202.shake256 (bvals input) 32 ⦄ := by
  unfold j
  step*
  have e := digest_back _ _ _ s_post to_slice_mut_back_post s1_post
  rw [e.1, s1_post1, e.2]
  rfl

@[step] theorem shake256_96_spec (seed : Array U8 32#usize) :
    shake256_96 seed ⦃ out => abytes out = Fips202.shake256 (abytes seed) 96 ⦄ := by
  unfold shake256_96
  step*
  have e := digest_back _ _ _ s1_post to_slice_mut_back_post s2_post
  rw [e.1, s2_post1, e.2, s_post, bvals_to_slice]
  rfl

@[step] theorem g_spec (input : Slice U8) :
    g input ⦃ a b =>
      abytes a = (Fips202.sha3_512 (bvals input)).take 32 ∧
      abytes b = (Fips202.sha3_512 (bvals input)).drop 32 ⦄ := by
  unfold g
  step*
  rw [to_slice_mut_back_post, to_slice_mut_back1_post, copy_fresh _ _ _ s_post s2_post s1_post1,
    copy_fresh _ _ _ s3_post s5_post (by simpa [Slice.length] using s4_post1), ← hash_post]
  simp [bvals, abytes, s1_post, s4_post, List.slice, List.map_drop, List.map_take]

private theorem seed_buffer {n : Usize} (seed : Array U8 32#usize) (s s1 s2 : Slice U8)
    (back : Slice U8 → Array U8 n) (hs : s.val = (Array.repeat n 0#u8).val)
    (hb : back = (Array.repeat n 0#u8).from_slice) (h1 : s1 = seed.to_slice)
    (h2 : s2.val = s.val.setSlice! 0 s1.val) (hn : 32 ≤ n.val) :
    abytes (back s2) = abytes seed ++ List.replicate (n.val-32) 0 := by
  have h := copy_into _ s s2 s1 0 hs h2
  rw [hb, abytes_from_slice _ _ h.2, h.1, abytes_repeat, h1, bvals_to_slice,
    setSlice_eq _ _ _ (by simp [abytes_length]; exact hn)]
  simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, abytes_length]
  rfl

private theorem byte_set {n : Usize} (a : Array U8 n) (i : Usize) (b : U8) :
    abytes (a.set i b) = (abytes a).set i.val b.val := by simp [abytes, Array.set_val_eq, List.map_set]

@[step] theorem prf_spec (seed : Array U8 32#usize) (nonce : U8) :
    prf seed nonce ⦃ out => abytes out = Fips202.shake256 (abytes seed ++ [nonce.val]) 128 ⦄ := by
  unfold prf
  step*
  have e := digest_back _ _ _ s4_post to_slice_mut_back1_post s5_post
  have hi := seed_buffer seed _ _ _ _ s_post to_slice_mut_back_post s1_post s2_post (by decide)
  rw [e.1, s5_post1, e.2, s3_post, bvals_to_slice, input2_post, byte_set, hi,
    List.set_append_right _ _ (by simp [abytes_length])]
  simp only [abytes_length]
  rfl

/-- A liveness hypothesis over the concrete FIPS 202 stream, independent of Rust. -/
def SampleTerminates (msg : List Nat) : Prop :=
  ∃ fuel, Fills fuel (Fips202.absorb 168 31 msg) []

@[step] theorem sample_ntt_spec (rho : Array U8 32#usize) (j i : U8)
    (h : SampleTerminates (abytes rho ++ [j.val,i.val])) :
    sample_ntt rho j i ⦃ a => ntt.Wf a ∧
      ntt.toPoly a = Spec.Exec.prims.SampleNTT (abytes rho ++ [j.val,i.val]) ⦄ := by
  obtain ⟨fuel, hf⟩ := h
  unfold sample_ntt
  step*
  have hi := seed_buffer rho _ _ _ _ s_post to_slice_mut_back_post s1_post s2_post (by decide)
  have msg : bvals s3 = abytes rho ++ [j.val,i.val] := by
    rw [s3_post, bvals_to_slice, input3_post, byte_set, input2_post, byte_set, hi,
      List.set_append_right _ _ (by simp [abytes_length]),
      List.set_append_right _ _ (by simp [abytes_length])]
    simp only [abytes_length]
    rfl
  have empty : accepted (Array.repeat 256#usize 0#u16) (0#usize).val = [] := rfl
  step with sample_loop_spec fuel state1 _ 0#usize (by decide) (by rw [empty]; simp)
    (by rwa [empty, state1_post, msg]) as ⟨_, out, hw, ho⟩
  simp only [primitives.wipe_lanes, bind_ok, WP.spec_ok]
  refine ⟨hw, ?_⟩
  change ntt.toPoly out = (Spec.Exec.sampleBlocks (lanes state1) []).map (fun x : Nat => (x : Spec.Zq)) at ho
  rw [state1_post, msg] at ho
  simpa [Spec.Exec.prims, ← List.map_eq_flatMap, Function.comp_def] using ho

end qum.keccak

namespace qum

/-- Instantiates every parameterized KEM theorem. The single hypothesis is
    liveness of rejection sampling on its actual FIPS 202 stream. -/
theorem exec_primsOK (live : ∀ (rho : Array U8 32#usize) (j i : U8),
    keccak.SampleTerminates (abytes rho ++ [j.val, i.val])) : PrimsOK Spec.Exec.prims where
  h := keccak.h_spec
  g := by
    intro s
    simpa [Spec.Exec.prims, List.splitAt_eq] using keccak.g_spec s
  j := keccak.j_spec
  prf := keccak.prf_spec
  sample := fun rho j i => keccak.sample_ntt_spec rho j i (live rho j i)

/-- All three deterministic X-Wing primitives refine their executable specifications. -/
theorem exec_xPrimsOK : XPrimsOK Spec.Exec.xPrims where
  shake := keccak.shake256_96_spec
  base := x25519.x25519_base_spec
  dh := x25519.x25519_spec

end qum
