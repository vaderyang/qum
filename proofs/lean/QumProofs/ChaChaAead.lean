import QumProofs.Aead
import QumProofs.Poly1305Aead
import QumProofs.ChaChaCrypt
open Aeneas Aeneas.Std Result

namespace qum.chacha

private theorem valid_loop_spec (t : Array U8 16#usize) (s : Slice U8) (d : U8) (i : Usize)
    (hs : s.length = 16) :
    valid_tag_loop t s d i ⦃ v => v = 0#u8 ↔
      d = 0#u8 ∧ t.val.drop i.val = s.val.drop i.val ⦄ := by
  unfold valid_tag_loop
  split
  · rename_i hi
    have ht : i.val < t.val.length := by scalar_tac
    have hm : i.val < s.val.length := by scalar_tac
    step*
    rw [v_post, i4_post,
      show diff1 = d ||| (i1 ^^^ i2) by apply UScalar.eq_of_val_eq; rw [diff1_post, UScalar.eq_of_val_eq i3_post],
      i1_post, i2_post,
      List.drop_eq_getElem_cons ht, List.drop_eq_getElem_cons hm, List.cons.injEq]
    have hz (a b c : U8) : a ||| (b ^^^ c) = 0#u8 ↔ a = 0#u8 ∧ b = c := by
      cases a; cases b; cases c; simp
    rw [hz, and_assoc]
  · simp only [WP.spec_ok, List.drop_of_length_le (show t.val.length ≤ i.val by scalar_tac),
      List.drop_of_length_le (show s.val.length ≤ i.val by scalar_tac), and_true]
termination_by 16-i.val
decreasing_by scalar_decr_tac

@[step] theorem valid_tag_spec (t : Array U8 16#usize) (s : Slice U8) (hs : s.length = 16) :
    valid_tag t s ⦃ v => v = true ↔ abytes t = bvals s ⦄ := by
  unfold valid_tag
  step with valid_loop_spec t s 0#u8 0#usize hs as ⟨diff, hd⟩
  simp only [lift, bind_ok, primitives.declassify, primitives.ct_barrier]
  step*
  have inj : Function.Injective (fun x : U8 => x.val) := fun _ _ => UScalar.eq_of_val_eq
  simp only [abytes, bvals, List.map_inj_right inj]
  simp at hd
  by_cases he : diff = 0#u8 <;> simp_all [Array.make_val, UScalar.cast_fromBool] <;> decide

/-- The dispatcher model applies the extracted closure to the original inputs. -/
private theorem crypt_dispatched_eq : crypt_dispatched = crypt := rfl

theorem tag_spec (k : Array U8 32#usize) (n : Array U8 12#usize)
    (a c : Slice U8) (ha : a.length < 2^64) (hc : c.length < 2^64) :
    tag k n a c ⦃ t => abytes t = RFC8439.tag (abytes k) (abytes n) (bvals a) (bvals c) ⦄ := by
  unfold tag
  simp only [simd.x86.dispatch, tag.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU816.call_once]
  step with block_spec as ⟨otk, ho⟩
  step with poly1305.authenticate_spec otk a c ha hc as ⟨t, ht⟩
  simp [lift, Array.to_slice_mut, primitives.wipe_bytes, ht, ho, RFC8439.tag, RFC8439.otk]

theorem seal_spec (k : Array U8 32#usize) (n : Array U8 12#usize)
    (a m : Slice U8) (ha : a.length < 2^64) (hm : m.length ≤ 65536) :
    aead_seal k n a m ⦃ v => vbytes v = RFC8439.sealAEAD (abytes k) (abytes n) (bvals a) (bvals m) ⦄ := by
  unfold aead_seal
  simp only [crypt_dispatched_eq]
  step with crypt_spec k n m hm as ⟨c, hc⟩
  have hl := congrArg List.length hc
  simp only [vbytes, List.length_map, RFC8439.crypt_length, bvals_length] at hl
  step with tag_spec k n a c.deref ha (by rw [Slice.length, deref_len, hl]; omega) as ⟨t, ht⟩
  simp only [lift, bind_ok]
  step with extend_spec c t.to_slice (by simp [hl]; scalar_tac) as ⟨v, hv⟩
  simp only [hv, bvals_to_slice, ht, bvals_deref, hc, RFC8439.sealAEAD]

theorem open_spec (k : Array U8 32#usize) (n : Array U8 12#usize)
    (a input : Slice U8) (ha : a.length < 2^64) (hm : input.length ≤ 65552) :
    aead_open k n a input ⦃ v => v.map vbytes =
      RFC8439.openAEAD (abytes k) (abytes n) (bvals a) (bvals input) ⦄ := by
  unfold aead_open
  dsimp only [crypt_dispatched_eq]
  split
  · rename_i h
    have : input.length < 16 := by scalar_tac
    simp [RFC8439.openAEAD, bvals_length, show ¬input.length ≥ 16 by omega]
  · rename_i h
    have hge : 16 ≤ input.length := by scalar_tac
    step as ⟨len, hl⟩
    step as ⟨c, hc, hcl⟩
    step with tag_spec k n a c ha (by scalar_tac) as ⟨t, ht⟩
    step as ⟨tail, htail, htl⟩
    step with valid_tag_spec t tail (by scalar_tac) as ⟨valid, hv⟩
    simp only [lift, Array.to_slice_mut, bind_ok, primitives.wipe_bytes]
    have hct : bvals c = (bvals input).take (input.length-16) := by
      simp [bvals, hc, List.slice, hl, List.map_take]
    have htg : bvals tail = (bvals input).drop (input.length-16) := by
      simp [bvals, htail, hl, List.map_drop]
    rw [ht, hct, htg] at hv
    unfold RFC8439.openAEAD
    simp only [bvals_length, decide_eq_true hge, Bool.true_and, beq_iff_eq]
    split
    · rename_i hvalid
      step with crypt_spec k n c (by scalar_tac) as ⟨r, hr⟩
      simp [Slice.length] at hv
      simp [((hv.mp hvalid).symm), hr, hct, Slice.length]
    · rename_i hbad
      simp [Slice.length] at hv
      simp [Slice.length]
      exact fun he => hbad (hv.mpr he.symm)

end qum.chacha

namespace qum

/-- The extracted file AEAD satisfies the complete stream contract. -/
theorem exec_aeadOK : AeadOK RFC8439.aead where
  seal_ok := fun k n a m hm => by
    simpa only [bvals_to_slice, RFC8439.aead] using chacha.seal_spec k n a.to_slice m (by simp) hm
  open_ok := fun k n a c hc => by
    simpa only [bvals_to_slice, RFC8439.aead] using chacha.open_spec k n a.to_slice c (by simp) hc
  seal_len := RFC8439.aeadCorrect.seal_len
  open_len := RFC8439.open_length

end qum
