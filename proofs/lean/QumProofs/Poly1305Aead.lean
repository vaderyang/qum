import QumProofs.Poly1305Update
import QumProofs.Poly1305Finish
open Aeneas Aeneas.Std Result

namespace qum.poly1305

private theorem step_mod (v w r : Nat) :
    ((v%p + w + 2^128)*r)%p = ((v+w+2^128)*r)%p := by
  conv_lhs => rw [← Nat.mod_mul_mod, Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc, Nat.mod_mul_mod]

private theorem padded_loop_spec (h r : Limbs) (input : Slice U8) (pos : Usize)
    (hh : Bounded h) (hx : limb r 0 < radix) (hy : limb r 1 < radix) (hz : limb r 2 < radix)
    (hp : pos.val ≤ input.length) :
    padded_loop h r input pos ⦃ out => Bounded out ∧ intval out % p =
      RFC8439.paddedAcc (intval r) (intval h % p) ((bvals input).drop pos.val) ⦄ := by
  unfold padded_loop
  dsimp only
  split
  · rename_i hlt
    step
    step
    have hcount : count.val = min 16 (input.length-pos.val) := by
      simp [count_post, i2_post]
    step
    step
    have hn : s.length ≤ 16 := by omega
    step with load_spec s hn as ⟨w, hw⟩
    step with update_spec h r w hh hx hy hz as ⟨h1, hb, hv⟩
    step with padded_loop_spec h1 r input i3 hb hx hy hz (by omega) as ⟨out, ho, hout⟩
    have hs : bvals s = ((bvals input).drop pos.val).take 16 := by
      have he : bvals s = ((bvals input).drop pos.val).take (i3.val-pos.val) := by
        simp [bvals, s_post, List.slice, List.map_take, List.map_drop]
      rw [he, i3_post, Nat.add_sub_cancel_left, hcount]
      by_cases hfull : 16 ≤ input.length - pos.val
      · rw [Nat.min_eq_left hfull]
      · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp [bvals_length]),
          List.take_of_length_le (by simp only [List.length_drop, bvals_length]; omega)]
    have hs' : ((bvals input).drop pos.val).isEmpty = false := by
      have hl : pos.val < (bvals input).length := by rw [bvals_length]; scalar_tac
      simpa using hl
    have he : ((intval h % p + RFC8439.le (bvals s) + 2^128) * intval r) % p =
        ((intval h + RFC8439.le (bvals s) + 2^128) * intval r) % p := by
      exact step_mod _ _ _
    have hd : (bvals input).drop i3.val = ((bvals input).drop pos.val).drop 16 := by
      rw [List.drop_drop]
      by_cases hfull : 16 ≤ input.length-pos.val
      · rw [i3_post, hcount, Nat.min_eq_left hfull]
      · have hi : i3.val = input.length := by omega
        rw [hi, @List.drop_of_length_le _ input.length (bvals input) (by rw [bvals_length]),
          @List.drop_of_length_le _ (pos.val+16) (bvals input) (by rw [bvals_length]; omega)]
    refine ⟨ho, ?_⟩
    rw [RFC8439.paddedAcc]
    simp only [hs', Bool.false_eq_true, ↓reduceIte]
    rw [show RFC8439.prime = p by rfl, ← hs, he, hout, hd, hv, hw]
  · have he : pos.val = input.length := by scalar_tac
    rw [List.drop_of_length_le (by rw [bvals_length, he]), RFC8439.paddedAcc]
    simpa using hh
termination_by input.length-pos.val
decreasing_by scalar_decr_tac

private theorem padded_spec (h r : Limbs) (s : Slice U8)
    (hh : Bounded h) (hx : limb r 0 < radix) (hy : limb r 1 < radix) (hz : limb r 2 < radix) :
    padded h r s ⦃ out => Bounded out ∧ intval out % p =
      RFC8439.paddedAcc (intval r) (intval h % p) (bvals s) ⦄ := by
  simpa [padded] using padded_loop_spec h r s 0#usize hh hx hy hz (by simp)

private theorem length_block (a c : Nat) (ha : a < 2^64) (hc : c < 2^64) :
    RFC8439.le (RFC8439.putLE 8 a ++ RFC8439.putLE 8 c) = a + 2^64*c := by
  rw [RFC8439.le_append, RFC8439.le_putLE, RFC8439.le_putLE, show 256^8 = 2^64 by decide,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  simp [RFC8439.putLE]

private theorem absorb_lengths (r h a c : Nat) (ha : a < 2^64) (hc : c < 2^64) :
    RFC8439.absorb r h (RFC8439.putLE 8 a ++ RFC8439.putLE 8 c) =
      (h + (a + 2^64*c) + 2^128) * r % p := by
  let xs := RFC8439.putLE 8 a ++ RFC8439.putLE 8 c
  have hl : xs.length = 16 := by simp [xs, RFC8439.putLE]
  have hn : xs.isEmpty = false := by cases e : xs <;> simp_all
  change RFC8439.absorb r h xs = _
  rw [RFC8439.absorb.eq_def]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  rw [List.take_of_length_le hl.le,
    List.drop_of_length_le hl.le, RFC8439.absorb.eq_def]
  simp only [List.isEmpty_nil, ↓reduceIte, RFC8439.polyStep, hl]
  rw [show RFC8439.le xs = a + 2^64*c from length_block a c ha hc]
  rfl

private theorem absorb_macData (r : Nat) (a c : RFC8439.Bytes)
    (ha : a.length < 2^64) (hc : c.length < 2^64) :
    RFC8439.absorb r 0 (RFC8439.macData a c) =
      ((RFC8439.paddedAcc r (RFC8439.paddedAcc r 0 a) c + (a.length + 2^64*c.length) + 2^128)*r)%p := by
  have he : RFC8439.macData a c = (a ++ RFC8439.pad16 a) ++
      ((c ++ RFC8439.pad16 c) ++ (RFC8439.putLE 8 a.length ++ RFC8439.putLE 8 c.length)) := by
    simp only [RFC8439.macData, List.append_assoc]
  rw [he, RFC8439.absorb_padded, RFC8439.absorb_padded, absorb_lengths _ _ _ _ ha hc]

/-- The Poly1305 call receives the entire counter-zero block and uses its first
    32 bytes. Both variable inputs fit the RFC's two 64-bit length fields. -/
theorem authenticate_spec (k : Array U8 64#usize) (a c : Slice U8)
    (ha : a.length < 2^64) (hc : c.length < 2^64) :
    authenticate k a c ⦃ t => abytes t =
      RFC8439.poly1305 ((abytes k).take 32) (RFC8439.macData (bvals a) (bvals c)) ⦄ := by
  unfold authenticate
  step*
  have hz : limb r 2 < radix := lt_trans ‹limb r 2 < top› (by decide)
  have hzero : Bounded (Array.repeat 3#usize 0#u64) := by unfold Bounded; decide
  step with padded_spec _ r a hzero (by assumption) (by assumption) hz as ⟨h1, hh1, hv1⟩
  step with padded_spec _ r c hh1 (by assumption) (by assumption) hz as ⟨h2, hh2, hv2⟩
  step*
  step with finish_spec h3 i7 h3_post as ⟨t, ht⟩
  simp only [primitives.wipe_lanes, bind_ok, WP.spec_ok, ht, RFC8439.poly1305]
  have hkey : bvals s = ((abytes k).take 32).take 16 := by
    simp [bvals, abytes, s_post, List.slice, List.map_take, Array.val_to_slice, List.take_take]
  have hpad : bvals s1 = (((abytes k).take 32).drop 16).take 16 := by
    simp [bvals, abytes, s1_post, List.slice, List.map_take, List.map_drop, Array.val_to_slice, List.drop_take, List.take_take]
  have hr : intval r = RFC8439.le (((abytes k).take 32).take 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff := by
    rw [r_post, i1_post]
    change i.val &&& CLAMP.val = _
    rw [i_post, hkey, CLAMP]; rfl
  have hl : lengths.val = a.length + 2^64*c.length := by
    have ea : i3.val = a.length := by
      simp [i3_post, UScalar.cast_val_eq, UScalarTy.numBits]
      change a.length < 2^128; omega
    have ec : i5.val = c.length := by
      simp [i5_post, UScalar.cast_val_eq, UScalarTy.numBits]
      change c.length < 2^128; omega
    have hshift : c.length * 2^64 < U128.size := by rw [U128.size, U128.numBits, UScalarTy.numBits]; omega
    rw [lengths_post]
    change i3.val ||| i6.val = _
    rw [ea, i6_post, ec, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hshift, Nat.mul_comm, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]
  rw [absorb_macData _ _ _ (by rwa [bvals_length]) (by rwa [bvals_length]), ← hr, i7_post, hpad,
    bvals_length, bvals_length, ← hl, h3_post1, ← step_mod, hv2, hv1]
  rfl

end qum.poly1305
