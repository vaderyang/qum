import QumProofs.KeccakParts
import QumProofs.KeccakPrims
import QumProofs.HmacSpec

open Aeneas Aeneas.Std Result

namespace qum.keccak

private abbrev prefix512 := Parts.absorbPrefix 72#usize (by decide)
private abbrev start512 := _root_.Array.replicate 25 (0 : UInt64)

/-- The Rust state represents all completed blocks and exactly the unfinished suffix. -/
def Sha3State.Represents (s : Sha3State) (msg : List Nat) : Prop :=
  let p := prefix512 start512 msg
  lanes s.state = p.1 ∧ s.used.val = p.2.length ∧ s.used.val < 72 ∧
    abytes s.tail = p.2 ++ List.replicate (72 - s.used.val) 0

theorem sha3_init_spec : Sha3State.new ⦃ s => s.Represents [] ⦄ := by
  simp [Sha3State.new, Sha3State.Represents, prefix512, Parts.absorbPrefix, lanes,
    Array.repeat_val, word, abytes_repeat, start512]
  rfl

theorem sha3_update_spec (s : Sha3State) (msg : List Nat) (h : s.Represents msg) (part : Slice U8) :
    s.update part ⦃ t => t.Represents (msg ++ bvals part) ⦄ := by
  obtain ⟨hs, hu, hlt, ht⟩ := h
  unfold Sha3State.update
  step with Parts.absorb_part_spec (r := 72#usize) (by decide) (by decide) s.state s.tail s.used part
    _ hu hlt ht as ⟨u, a, buf, he, hbound, hstate, hbuf⟩
  simp only [Sha3State.Represents, prefix512, Parts.absorbPrefix_append (r := 72#usize)
    (by decide) start512 msg (bvals part), ← hs]
  exact ⟨hstate, he, hbound, hbuf⟩

theorem sha3_finish_spec (s : Sha3State) (msg : List Nat) (h : s.Represents msg) :
    s.finish ⦃ out => abytes out = Fips202.sha3_512 msg ⦄ := by
  obtain ⟨hs, hu, hlt, ht⟩ := h
  let pending := (prefix512 start512 msg).2
  have he : prefix512 start512 msg = (lanes s.state, pending) := by rw [hs]
  unfold Sha3State.finish
  step as ⟨b, hb⟩
  step as ⟨last, hlast⟩
  step as ⟨mark, hm, _⟩
  step as ⟨b', hb'⟩
  step as ⟨block, hblock⟩
  have hl : block.length = 72 := by rw [hblock]; simp
  have hbytes : bvals block = pending ++ pad (72-pending.length) 6 := by
    rw [hblock, bvals_to_slice, hb',
      show abytes (b.set 71#usize mark) = (abytes b).set 71 mark.val by
        simp [abytes, Array.set_val_eq, List.map_set], hm, UScalar.val_or]
    have hlast' : last.val = (abytes b)[71]! := by
      rw [hlast, abytes, getElem!_pos _ _ (by simp), List.getElem_map]
    have hb'' : abytes b = (abytes s.tail).set s.used.val 6 := by
      rw [hb]; simp [abytes, Array.set_val_eq, List.map_set]
    rw [hlast', hb'', ht, hu]
    exact Parts.finalize_buffer (r := 72#usize) 6 pending (hu ▸ hlt)
  step with block_spec s.state block (by omega) (pending ++ pad (72-pending.length) 6) 72 0 hl (by simp [hbytes]) as ⟨a, ha⟩
  have hfinal := ha.trans (Parts.absorbPrefix_finish (r := 72#usize) (by decide) 6 msg _ pending he)
  step as ⟨dst, back, hd, hb⟩
  have hlen : dst.length = 64 := by rw [Slice.length, hd, Array.length_eq]; rfl
  step with squeeze_block_spec a dst (by omega) as ⟨out, hsize, hout⟩
  rw [hb, abytes_from_slice _ _ (hsize.trans hlen : out.val.length = (64#usize).val), hout,
    hlen, hfinal, Fips202.sha3_512, spec_sponge_fold]
  rfl

/-- Execute the translated update once per fragment, allowing empty fragments. -/
def hashFragments (s : Sha3State) : List (Slice U8) → Result (Array U8 64#usize)
  | [] => s.finish
  | x :: rest => s.update x >>= fun t => hashFragments t rest

theorem sha3_fragments_spec (parts : List (Slice U8)) :
    (Sha3State.new >>= fun s => hashFragments s parts)
      ⦃ out => abytes out = Fips202.sha3_512 (parts.flatMap bvals) ⦄ := by
  have go (s : Sha3State) (msg : List Nat) (h : s.Represents msg) (xs : List (Slice U8)) :
      hashFragments s xs ⦃ out => abytes out = Fips202.sha3_512 (msg ++ xs.flatMap bvals) ⦄ := by
    induction xs generalizing s msg with
    | nil => simpa [hashFragments] using sha3_finish_spec s msg h
    | cons x xs ih =>
      simp only [hashFragments, List.flatMap_cons]
      step with sha3_update_spec s msg h x as ⟨t, ht⟩
      simpa [List.append_assoc] using ih t _ ht
  step with sha3_init_spec as ⟨s, hs⟩
  simpa using go s [] hs parts

private theorem pad_loop_spec (key : Slice U8) (block : Array U8 72#usize) (i : Usize)
    (hk : key.length ≤ 72) :
    hmac_pad_loop key block i ⦃ result => ∀ j < 72, result.val[j]! =
      if i.val ≤ j ∧ j < key.length then block.val[j]! ^^^ key.val[j]! else block.val[j]! ⦄ := by
  unfold hmac_pad_loop
  dsimp only
  split
  · step*
    rw [result_post j j_post, i5_post, a_post, Array.set_val_eq]
    have hj : j < block.val.length := by simpa using j_post
    rw [getElem!_pos (block.val.set i.val i4) j (by simpa using hj)]
    by_cases he : j = i.val
    · subst j
      have hlt : i.val < key.val.length := by scalar_tac
      simp only [Nat.not_succ_le_self, false_and, ite_false, List.getElem_set_self,
        le_refl, hlt, and_self, ite_true]
      rw [getElem!_pos block.val i.val hj, getElem!_pos key.val i.val hlt, ← i2_post, ← i3_post]
      exact congrArg UScalar.mk (by rw [i4_post1])
    · have hle : i.val + 1 ≤ j ↔ i.val ≤ j := by omega
      simp only [hle, List.getElem_set_ne (Ne.symm he), getElem!_pos block.val j hj]
  · simp only [WP.spec_ok]
    intro j hj
    rw [ite_eq_right (by scalar_tac)]
termination_by 72 - i.val
decreasing_by scalar_decr_tac

private theorem pad_spec (key : Slice U8) (p : U8) (hk : key.length ≤ 72) :
    hmac_pad key p ⦃ out => abytes out = HmacSha3.padded (bvals key) p.val ⦄ := by
  unfold hmac_pad
  step with pad_loop_spec key _ 0#usize hk as ⟨out, hout⟩
  apply List.ext_getElem
  · simp only [HmacSha3.padded, abytes_length, List.length_append, List.length_map, List.length_replicate, bvals_length]
    change 72 = _
    omega
  intro j hj hj'
  have h : j < 72 := by rw [abytes_length] at hj; exact hj
  have hbyte := hout j h
  have hjout : j < out.val.length := by simpa using h
  have hpad : (Array.repeat 72#usize p).val[j]! = p := by
    rw [Array.repeat_val, getElem!_pos (List.replicate (72#usize).val p) j (by rw [List.length_replicate]; exact h), List.getElem_replicate]
  rw [show (abytes out)[j] = (out.val[j]!).val by
    rw [getElem!_pos out.val j hjout]; exact List.getElem_map .., hbyte, hpad]
  simp only [Nat.zero_le, true_and]
  by_cases hkey : j < key.length
  · simp [HmacSha3.padded, bvals, hkey, Slice.length, List.getElem_append_left, UScalar.val_xor]
  · have hlen : key.val.length ≤ j := Nat.le_of_not_gt hkey
    simp [HmacSha3.padded, bvals, hkey, List.getElem_append_right, hlen]

private theorem hmac_short_spec (key msg : Slice U8) (hk : key.length ≤ 72) :
    hmac_short key msg ⦃ out => abytes out = Fips202.sha3_512
      (HmacSha3.padded (bvals key) 92 ++ Fips202.sha3_512 (HmacSha3.padded (bvals key) 54 ++ bvals msg)) ⦄ := by
  unfold hmac_short
  step with sha3_init_spec as ⟨s, hs⟩
  step with pad_spec key 54#u8 hk as ⟨inner, hi⟩
  step as ⟨is, his⟩
  step with sha3_update_spec s [] hs is as ⟨s', hs'⟩
  step
  step
  step with sha3_update_spec s' _ hs' msg as ⟨s'', hs''⟩
  step with sha3_finish_spec s'' _ hs'' as ⟨digest, hd⟩
  step with pad_spec key 92#u8 hk as ⟨outer, ho⟩
  step as ⟨os, hos⟩
  step with sha3_update_spec s [] hs os as ⟨t, ht⟩
  step
  step
  step as ⟨ds, hds⟩
  step with sha3_update_spec t _ ht ds as ⟨t', ht'⟩
  step
  step
  step with sha3_finish_spec t' _ ht' as ⟨out, hout⟩
  simpa only [his, hos, hds, bvals_to_slice, hd, hi, ho, List.nil_append] using hout

theorem hmac_sha3_512_spec (key msg : Slice U8) :
    hmac_sha3_512 key msg ⦃ out => abytes out = HmacSha3.mac (bvals key) (bvals msg) ⦄ := by
  unfold hmac_sha3_512
  dsimp only
  split
  · have hlt : 72 < key.length := by scalar_tac
    step with sha3_512_spec key as ⟨reduced, hr⟩
    step as ⟨s, hs⟩
    step with hmac_short_spec s msg (by rw [hs]; simp) as ⟨out, ho⟩
    step
    step
    simpa [HmacSha3.mac, bvals_length, hlt, hs, bvals_to_slice, hr] using ho
  · have hk : key.length ≤ 72 := by scalar_tac
    simpa [HmacSha3.mac, bvals_length, Nat.not_lt.mpr hk] using hmac_short_spec key msg hk

end qum.keccak
