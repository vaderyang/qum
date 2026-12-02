import QumProofs.Blake2bHash
import QumProofs.Rfc9106

open Aeneas Aeneas.Std Result qum.blake2b

namespace qum.kdf.algorithm

private theorem counter_room : 4*Usize.max+40 ≤ U128.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;>
    simp [U32.max, U32.numBits, U64.max, U64.numBits, U128.max, U128.numBits]

private theorem le32_bits (word : BitVec 32) : word.toLEBytes = RFC9106.le32 word.toNat := by
  apply List.ext_getElem
  · simp [RFC9106.le32, BitVec.toLEBytes_length]
  · intro j hj _
    have hj4 : j < 4 := by simpa [BitVec.toLEBytes_length] using hj
    simp only [RFC9106.le32, List.getElem_map, List.getElem_range, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_getElem_eq
    intro k hk
    rw [BitVec.getElem_toLEBytes_eq_getElem word j k hj hk (by omega),
      BitVec.getElem_setWidth_eq_decide_getElem]
    simp [show k < 32 by omega, show 8*j+k < 32 by omega]

theorem le32_array (n : U32) : arrayBytes (core.num.U32.to_le_bytes n) = RFC9106.le32 n.val := by
  simpa [core.num.U32.to_le_bytes, arrayBytes, List.map_map, Function.comp_def] using le32_bits n.bv

theorem le32_length (n : Nat) : (RFC9106.le32 n).length = 4 := by
  simp [RFC9106.le32]

theorem array_bytes_from_slice {n : Usize} (a : Array U8 n) (b : Slice U8) (hle : b.length = n.val) :
    arrayBytes (Array.from_slice a b) = byteValues b := by
  simp [arrayBytes, byteValues, Array.from_slice_val _ _ hle]

private theorem update_append (s : RFC7693.State) (a b : RFC7693.Bytes) :
    RFC7693.update (RFC7693.update s a) b = RFC7693.update s (a ++ b) := by
  simp [RFC7693.update, List.foldl_append]

@[step] private theorem update_u32_spec (h : Hasher) (n : U32)
    (hu : h.used.val ≤ 128) (hc : h.byteCount + 4 ≤ U128.max) :
    update_u32 h n ⦃ st => st.model = RFC7693.update h.model (RFC9106.le32 n.val) ∧
      st.used.val ≤ 128 ∧ st.byteCount = h.byteCount + 4 ⦄ := by
  unfold update_u32
  simp only [lift, bind_ok]
  step with Hasher.update_spec as ⟨out, ho, hused, hcnt⟩
  simp_all [le32_array]

@[step] private theorem update_field_spec (h : Hasher) (data : Slice U8)
    (hu : h.used.val ≤ 128) (hc : h.byteCount + 4 + data.length ≤ U128.max) :
    update_field h data ⦃ st => st.model = RFC7693.update h.model (RFC9106.lengthField (byteValues data)) ∧
      st.used.val ≤ 128 ∧ st.byteCount = h.byteCount + 4 + data.length ⦄ := by
  unfold update_field
  simp only [lift, bind_ok]
  step with update_u32_spec as ⟨st, hst, hsu, hsc⟩
  step with Hasher.update_spec st data hsu (by omega) as ⟨st', hst', hsu', hsc'⟩
  have he : RFC9106.le32 (UScalar.cast .U32 data.len).val = RFC9106.le32 data.length := by
    have hw : BitVec.ofNat 32 (UScalar.cast .U32 data.len).val = BitVec.ofNat 32 data.length := by
      apply BitVec.eq_of_toNat_eq
      simp [UScalar.cast_val_eq]
    simp only [RFC9106.le32, hw]
  rw [hst', hst, update_append, he]
  simp [RFC9106.lengthField, hsu', hsc', hsc]

@[step] theorem initial_hash_spec (password salt secret ad : Slice U8)
    (settings : Settings) (tag : U32) (out : Slice U8) (ho : out.length = 64) :
    initial_hash password salt secret ad settings tag out ⦃ dst =>
      dst.length = 64 ∧ byteValues dst =
        RFC9106.initialHash (byteValues password) (byteValues salt) (byteValues secret) (byteValues ad)
          settings.passes.val settings.m_cost.val settings.lanes.val tag.val ⦄ := by
  have hw := counter_room
  have hp := Slice.length_ineq password
  have hs := Slice.length_ineq salt
  have hk := Slice.length_ineq secret
  have ha := Slice.length_ineq ad
  change password.length ≤ Usize.max at hp
  change salt.length ≤ Usize.max at hs
  change secret.length ≤ Usize.max at hk
  change ad.length ≤ Usize.max at ha
  unfold initial_hash
  step*
  simp_all [update_append, List.append_assoc, RFC9106.initialHash, RFC7693.hash]

@[step] private theorem hash_prefixed_spec (input : Slice U8) (len : U32) (out : Slice U8)
    (h : out.length ≤ 64) :
    hash_prefixed input len out ⦃ dst => dst.length = out.length ∧
      byteValues dst = RFC7693.hash (RFC9106.le32 len.val ++ byteValues input) out.length ⦄ := by
  have hw := counter_room
  have hi : input.length ≤ Usize.max := Slice.length_ineq input
  unfold hash_prefixed
  step*
  simp_all [update_append, RFC7693.hash]

private theorem take_copied {α : Type} (l patch : List α) (i : Nat)
    (hi : i+patch.length ≤ l.length) :
    (l.setSlice! i patch).take (i+patch.length) = l.take i ++ patch := by
  have hli : i ≤ l.length := by omega
  have hpl : patch.length ≤ l.length-i := by omega
  have ht : (l.take i).take (i+patch.length) = l.take i :=
    List.take_of_length_le (by simp [Nat.min_eq_left hli])
  simp [List.setSlice!, List.take_append, Nat.min_eq_left hli, Nat.min_eq_left hpl, ht]

@[step] private theorem copy_digest_prefix_spec (out : Slice U8) (offset : Usize)
    (digest : Array U8 64#usize) (hi : offset.val+32 ≤ out.length) :
    copy_digest_prefix out offset digest ⦃ dst => dst.length = out.length ∧
      (byteValues dst).take (offset.val+32) = (byteValues out).take offset.val ++ (arrayBytes digest).take 32 ⦄ := by
  unfold copy_digest_prefix
  step*
  have hp : s1.val = digest.val.take 32 := by
    simpa [List.slice] using s1_post
  have hval : byteValues (index_mut_back s2) =
      (byteValues out).setSlice! offset.val ((arrayBytes digest).take 32) := by
    simp [byteValues, arrayBytes, s_post2, s2_post, hp, List.map_setSlice!, List.map_take]
  have hpatch : ((arrayBytes digest).take 32).length = 32 := by simp
  refine ⟨?_, ?_⟩
  · rw [← byteValues_length, hval, List.length_setSlice!, byteValues_length]
  · rw [hval]
    simpa [hpatch] using take_copied (byteValues out) ((arrayBytes digest).take 32) offset.val
      (by simpa [hpatch] using hi)

private theorem long_output_loop (out : Slice U8) (len offset : Usize) (digest : Array U8 64#usize)
    (hlen : len.val = out.length) (hoff : offset.val ≤ out.length) :
    hash_long_loop out len digest offset ⦃ dst next q =>
      dst.length = out.length ∧ q.val ≤ dst.length ∧ dst.length-q.val ≤ 64 ∧
      (byteValues dst).take q.val ++ RFC7693.hash (arrayBytes next) (dst.length-q.val) =
        (byteValues out).take offset.val ++ RFC9106.longTail (arrayBytes digest) (out.length-offset.val) ⦄ := by
  unfold hash_long_loop
  step as ⟨remain, hremain, _⟩
  split
  · step as ⟨s, hs⟩
    step as ⟨initial, back, hinit, hback⟩
    have hil : initial.length = 64 := by simp [Slice.length, hinit]
    step with hash_spec s initial (by omega) as ⟨next, hnext, hhash⟩
    have hnext' : arrayBytes (back next) = RFC7693.hash (arrayBytes digest) 64 := by
      rw [hback, array_bytes_from_slice (Array.repeat 64#usize 0#u8) next (hnext.trans hil),
        hhash, hs, bytes_to_slice, hil]
    step as ⟨_, _, _, _⟩
    simp only [primitives.wipe_bytes, bind_ok]
    step with copy_digest_prefix_spec as ⟨dst, hd, hprefix⟩
    step as ⟨position, hp⟩
    have hmore : 64 < out.length-offset.val := by scalar_tac
    step with long_output_loop dst len position (back next) (by omega) (by omega)
      as ⟨result, tail, q, hr, hq, hleft, hfinal⟩
    have ht : RFC9106.longTail (arrayBytes digest) (out.length-offset.val) =
        (RFC7693.hash (arrayBytes digest) 64).take 32 ++
          RFC9106.longTail (RFC7693.hash (arrayBytes digest) 64) (out.length-offset.val-32) := by
      rw [RFC9106.longTail, ite_eq_right (by omega : ¬ out.length-offset.val ≤ 64)]
    refine ⟨hr.trans hd, hq, hleft, ?_⟩
    rw [hfinal, hp, hprefix, hnext', hd, ht, List.append_assoc]
    rw [show out.length-(offset.val+32) = out.length-offset.val-32 by omega]
  · have hleft : out.length-offset.val ≤ 64 := by scalar_tac
    have ht : RFC9106.longTail (arrayBytes digest) (out.length-offset.val) =
        RFC7693.hash (arrayBytes digest) (out.length-offset.val) := by
      rw [RFC9106.longTail, ite_eq_left hleft]
    simp only [WP.spec_ok, WP.uncurry', hoff, hleft, true_and, ht]
termination_by len.val-offset.val
decreasing_by scalar_decr_tac

@[step] theorem hash_long_spec (input out : Slice U8) (h : out.length ≤ U32.max) :
    hash_long input out ⦃ dst => dst.length = out.length ∧
      byteValues dst = RFC9106.hashLong (byteValues input) out.length ⦄ := by
  unfold hash_long
  dsimp only
  have hc : (UScalar.cast .U32 out.len).val = out.length := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  split
  · simp only [lift, bind_ok]
    step with hash_prefixed_spec as ⟨dst, hd, hout⟩
    simp [hd, hout, hc, RFC9106.hashLong, show out.length ≤ 64 by scalar_tac]
  · simp only [lift, bind_ok, Array.to_slice_mut]
    step with hash_prefixed_spec as ⟨first, hf, hfirst⟩
    let init := Array.repeat 64#usize 0#u8
    have hf' : arrayBytes (init.from_slice first) =
        RFC7693.hash (RFC9106.le32 out.length ++ byteValues input) 64 := by
      rw [array_bytes_from_slice _ _ hf, hfirst, hc]
      simp
    step with copy_digest_prefix_spec as ⟨dst, hd, hprefix⟩
    step with long_output_loop dst out.len 32#usize (init.from_slice first) (by scalar_tac) (by scalar_tac)
      as ⟨res, tail, pos, hr, hpos, hleft, hfinal⟩
    step as ⟨suffix, restore, hsuf, hsuflen, hrestore⟩
    step with hash_spec as ⟨more, hm, hmore⟩
    have hset : byteValues (restore more) = (byteValues res).setSlice! pos.val (byteValues more) := by
      simp [byteValues, hrestore]
    have hval : byteValues (restore more) = (byteValues res).take pos.val ++ byteValues more := by
      have hm' : (byteValues more).length = (byteValues res).length-pos.val := by simp [hm, hsuflen]
      have hdrop : (byteValues res).drop (pos.val+(byteValues more).length) = [] :=
        List.drop_eq_nil_of_le (by rw [hm']; omega)
      rw [hset]
      simp only [List.setSlice!, ← hm', Nat.min_self, List.take_length, hdrop, List.append_nil]
    have hlen : (restore more).length = out.length := by
      rw [← byteValues_length, hset, List.length_setSlice!, byteValues_length, hr, hd]
    simp only [primitives.wipe_bytes, bind_ok, WP.spec_ok]
    refine ⟨hlen, ?_⟩
    rw [hval, hmore, bytes_to_slice, hsuflen, hfinal, hprefix, hf', hd]
    simp [RFC9106.hashLong, show ¬ out.length ≤ 64 by scalar_tac]

end qum.kdf.algorithm
