import QumProofs.ChaChaAead
import QumProofs.EnvelopeSpec
import QumProofs.CtSelect
import QumProofs.Hmac

open Aeneas Aeneas.Std Result
namespace qum.envelope

/-- The header digest hashes the entire received byte slice after its domain tag. -/
theorem digest_spec (label data : Slice U8) :
    digest label data ⦃ h => abytes h = Fips202.sha3_512 (bvals label ++ bvals data) ⦄ := by
  unfold digest
  step with keccak.sha3_init_spec as ⟨s,hs⟩
  step with keccak.sha3_update_spec s [] hs label as ⟨t,ht⟩
  step with keccak.sha3_update_spec t _ ht data as ⟨u,hu⟩
  step with keccak.sha3_finish_spec u _ hu as ⟨h,hh⟩
  simpa only [List.nil_append] using hh

theorem zero_mask_spec (x : U8) :
    zero_mask x ⦃ m => m = if x = 0#u8 then 255#u8 else 0#u8 ⦄ := by
  unfold zero_mask
  step*
  exact implicit_rejection.mask_value x i2 (by simpa only [i1_post, i_post] using i2_post)

private theorem diff_loop_spec (a b : Slice U8) (diff : U8) (i : Usize) (hn : a.val.length = b.val.length) :
    eq_mask_loop a b diff i ⦃ d => d = 0#u8 ↔ diff = 0#u8 ∧ a.val.drop i.val = b.val.drop i.val ⦄ := by
  unfold eq_mask_loop
  dsimp only
  split
  · have ha : i.val < a.val.length := by scalar_tac
    have hb : i.val < b.val.length := by omega
    step*
    rw [d_post, i5_post,
      show diff1 = diff ||| (i2 ^^^ i3) by
        apply UScalar.eq_of_val_eq
        rw [diff1_post, UScalar.eq_of_val_eq i4_post],
      implicit_rejection.diff_zero, i2_post, i3_post,
      List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, List.cons.injEq, and_assoc]
  · simp only [WP.spec_ok, List.drop_of_length_le (show a.val.length ≤ i.val by scalar_tac),
      List.drop_of_length_le (show b.val.length ≤ i.val by scalar_tac), and_true]
termination_by a.val.length-i.val
decreasing_by scalar_decr_tac

/-- The fixed-width tag and audience comparisons produce the full mask only for equal byte strings. -/
theorem eq_mask_spec (a b : Slice U8) (hn : a.val.length = b.val.length) :
    eq_mask a b ⦃ m => m = if a.val = b.val then 255#u8 else 0#u8 ⦄ := by
  unfold eq_mask
  step with diff_loop_spec a b 0#u8 0#usize hn as ⟨d,hd⟩
  step with zero_mask_spec d as ⟨m,hm⟩
  simpa [hd] using hm

end qum.envelope

namespace qum.chacha

/-- Both tag outcomes compute the complete ChaCha plaintext. Only equality with the
    RFC 8439 tag produces a full mask. This covers the stanza and audience widths. -/
theorem open_masked_spec (k : Array U8 32#usize) (n : Array U8 12#usize)
    (a input : Slice U8) (ha : a.length < 2^64) (hmin : 16 ≤ input.length)
    (hmax : input.length ≤ 65552) :
    open_masked k n a input ⦃ pair =>
      let c := (bvals input).take (input.length-16)
      vbytes pair.1 = RFC8439.crypt (abytes k) (abytes n) 1 c ∧
        pair.2 = if (bvals input).drop (input.length-16) = RFC8439.tag (abytes k) (abytes n) (bvals a) c
          then 255#u8 else 0#u8 ⦄ := by
  unfold open_masked
  dsimp only
  step as ⟨len, hl⟩
  step as ⟨c, hc, hcl⟩
  step with tag_spec k n a c ha (by scalar_tac) as ⟨t, ht⟩
  simp only [lift, bind_ok]
  step as ⟨tail, htail, htl⟩
  step with envelope.eq_mask_spec t.to_slice tail (by scalar_tac) as ⟨m,hm⟩
  simp only [Array.to_slice_mut, bind_ok, primitives.wipe_bytes]
  simp only [show crypt_dispatched = crypt by rfl]
  step with crypt_spec k n c (by scalar_tac) as ⟨r,hr⟩
  have hct : bvals c = (bvals input).take (input.length-16) := by
    simp [bvals, hc, List.slice, hl, List.map_take]
  have htg : bvals tail = (bvals input).drop (input.length-16) := by
    simp [bvals, htail, hl, List.map_drop]
  have inj : Function.Injective (fun x : U8 => x.val) := fun _ _ => UScalar.eq_of_val_eq
  have eqv : t.to_slice.val = tail.val ↔ bvals tail = abytes t := by
    simp [bvals,abytes,List.map_inj_right inj,Array.val_to_slice,eq_comm]
  simp only [eqv,htg,ht,hct] at hm
  exact ⟨hr.trans (by rw [hct]),hm⟩

end qum.chacha
