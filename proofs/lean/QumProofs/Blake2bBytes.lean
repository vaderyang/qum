import QumProofs.Blake2b
import QumProofs.Rfc8439Bytes

open Aeneas Aeneas.Std Result

namespace qum.blake2b

def arrayBytes {n : Usize} (b : Array U8 n) : RFC7693.Bytes := b.val.map U8.bv
def sliceWords (s : Slice U64) : List RFC7693.Word := s.val.map U64.bv

@[simp] theorem arrayBytes_length {n : Usize} (b : Array U8 n) :
    (arrayBytes b).length = n.val := by simp [arrayBytes]
@[simp] theorem sliceWords_length (s : Slice U64) : (sliceWords s).length = s.length := by
  simp [sliceWords, Slice.length]
@[simp] theorem bytes_to_slice {n : Usize} (b : Array U8 n) :
    byteValues b.to_slice = arrayBytes b := by simp [byteValues, arrayBytes, Array.val_to_slice]
@[simp] theorem words_to_slice {n : Usize} (b : Array U64 n) :
    sliceWords b.to_slice = wordValues b := by simp [sliceWords, wordValues, Array.val_to_slice]

@[simp] theorem arrayBytes_set {n : Usize} (a : Array U8 n) (i : Usize) (x : U8) :
    arrayBytes (a.set i x) = (arrayBytes a).set i.val x.bv := by
  simp [arrayBytes, Array.set_val_eq, List.map_set]

theorem index_byte (a : Slice U8) (i : Usize) (hi : i.val < a.length) :
    Slice.index_usize a i ⦃ x => x.bv = (byteValues a)[i.val]! ⦄ := by
  step
  rw [x_post, byteValues, getElem!_pos _ _ (by simpa [Slice.length] using hi), List.getElem_map]

theorem sliceWords_get (s : Slice U64) (i : Nat) (hi : i < s.val.length) :
    (sliceWords s)[i]! = s.val[i].bv := by
  rw [sliceWords, getElem!_pos _ _ (by simpa using hi), List.getElem_map]

@[step] theorem load_word_spec (input : Slice U8) (i : Usize) (h : i.val+8 ≤ input.length) :
    load_word input i ⦃ x => x.bv = RFC7693.wordAt (byteValues input) i.val ⦄ := by
  unfold load_word
  repeat (first | step with index_byte | step)
  change (BitVec.fromLEBytes [i1.bv, i3.bv, i5.bv, i7.bv, i9.bv, i11.bv, i13.bv, i15.bv]).cast (by rfl) = _
  have hseq : List.range' i.val 8 =
      [i.val, i.val+1, i.val+2, i.val+3, i.val+4, i.val+5, i.val+6, i.val+7] := by
    simp [List.range', Nat.add_assoc]
  have hdata : [i1.bv, i3.bv, i5.bv, i7.bv, i9.bv, i11.bv, i13.bv, i15.bv] =
      (List.range' i.val 8).map (fun j => (byteValues input)[j]!) := by
    rw [hseq]
    simp only [List.map_cons, List.map_nil, *]
  apply BitVec.eq_of_toNat_eq
  simp only [RFC7693.wordAt, BitVec.toNat_cast]
  let data := (List.range' i.val 8).map (fun j => (byteValues input)[j]!)
  have hle : RFC8439.le ((List.range' i.val 8).map fun j => (byteValues input)[j]!.toNat) =
      (BitVec.fromLEBytes data).toNat := by
    rw [RFC8439.le_fromLEBytes, List.map_map]
    rfl
  have hsize : (BitVec.fromLEBytes data).toNat < 2^64 := by
    have he : data.length = 8 := by simp [data]
    simpa only [he] using (BitVec.fromLEBytes data).isLt
  rw [hle]
  change _ = (BitVec.fromLEBytes data).toNat % 2^64
  rw [Nat.mod_eq_of_lt hsize]
  exact congrArg (fun data => (BitVec.fromLEBytes data).toNat) hdata

private theorem serialize_loop (src : Slice U64) (out : Slice U8) (i : Usize)
    (hfit : out.length ≤ 8 * src.length)
    (hprefix : ∀ j < i.val, j < out.length →
      (byteValues out)[j]! = RFC7693.byteAt (sliceWords src) j) :
    write_words_loop src out i ⦃ dst => dst.length = out.length ∧
      ∀ j < dst.length, (byteValues dst)[j]! = RFC7693.byteAt (sliceWords src) j ⦄ := by
  unfold write_words_loop
  dsimp only
  split
  · rename_i hi
    have hlt : i.val < out.length := by scalar_tac
    step as ⟨widx, hwidx⟩
    step as ⟨word, hw⟩
    step as ⟨off, hoff⟩
    step as ⟨shift, hshift⟩
    step as ⟨low, hlo, _⟩
    simp only [lift, bind_ok]
    step as ⟨buf, hbuf⟩
    step as ⟨j, hj⟩
    have hlen : buf.length = out.length := by simp [hbuf, Slice.length, Slice.set_val_eq]
    have hnew : (byteValues buf)[i.val]! = RFC7693.byteAt (sliceWords src) i.val := by
      have hidx : widx.val < src.val.length := by
        simp only [Slice.length] at hfit hlt ⊢
        omega
      rw [hbuf, byteValues, Slice.set_val_eq, List.map_set,
        getElem!_pos _ _ (by simpa [Slice.length] using hlt), List.getElem_set_self]
      apply BitVec.eq_of_toNat_eq
      unfold RFC7693.byteAt
      rw [← hwidx, sliceWords_get _ _ hidx]
      simp [hlo, hshift, hoff, Nat.shiftRight_eq_div_pow, hw]
    have hprefix' : ∀ k < j.val, k < buf.length →
        (byteValues buf)[k]! = RFC7693.byteAt (sliceWords src) k := by
      intro k hk hkd
      by_cases he : k = i.val
      · simpa [he] using hnew
      · rw [hbuf, byteValues, Slice.set_val_eq, List.map_set,
          getElem!_pos _ _ (by simpa [Slice.length, hlen] using hkd), List.getElem_set_ne (by omega)]
        rw [← getElem!_pos _ _ (by simpa [byteValues, Slice.length, hlen] using hkd)]
        exact hprefix k (by omega) (by omega)
    step with serialize_loop src buf j (by omega) hprefix' as ⟨dst, hd, hh⟩
    exact ⟨hd.trans hlen, hh⟩
  · simp only [WP.spec_ok, true_and]
    intro j hj
    exact hprefix j (by scalar_tac) hj
termination_by out.length-i.val
decreasing_by scalar_decr_tac

@[step] theorem write_words_spec (src : Slice U64) (out : Slice U8)
    (h : out.length ≤ 8 * src.length) :
    write_words src out ⦃ dst => dst.length = out.length ∧
      byteValues dst = RFC7693.bytes (sliceWords src) out.length ⦄ := by
  unfold write_words
  step with serialize_loop src out 0#usize h (by simp) as ⟨dst, hlen, hp⟩
  refine ⟨hlen, ?_⟩
  apply List.ext_getElem
  · simp [RFC7693.bytes, hlen]
  · intro j hj _
    simpa only [getElem!_pos (byteValues dst) j hj, RFC7693.bytes, List.getElem_map, List.getElem_range] using
      hp j (by simpa using hj)

private theorem deserialize_loop (src : Slice U8) (out : Slice U64) (i : Usize)
    (hfit : 8 * out.length ≤ src.length)
    (hprefix : ∀ j < i.val, j < out.length →
      (sliceWords out)[j]! = RFC7693.wordAt (byteValues src) (8*j)) :
    read_words_loop src out i ⦃ dst => dst.length = out.length ∧
      ∀ j < dst.length, (sliceWords dst)[j]! = RFC7693.wordAt (byteValues src) (8*j) ⦄ := by
  unfold read_words_loop
  dsimp only
  split
  · rename_i hi
    have hlt : i.val < out.length := by scalar_tac
    step as ⟨off, hoff⟩
    step with load_word_spec as ⟨word, hw⟩
    step as ⟨buf, hbuf⟩
    step as ⟨j, hj⟩
    have hlen : buf.length = out.length := by simp [hbuf, Slice.length, Slice.set_val_eq]
    have hprefix' : ∀ k < j.val, k < buf.length →
        (sliceWords buf)[k]! = RFC7693.wordAt (byteValues src) (8*k) := by
      intro k hk hkd
      rw [hbuf, sliceWords, Slice.set_val_eq, List.map_set,
        getElem!_pos _ _ (by simpa [Slice.length, hlen] using hkd)]
      by_cases he : k = i.val
      · subst k
        rw [List.getElem_set_self, hw, hoff]
      · rw [List.getElem_set_ne (by omega),
          ← getElem!_pos _ _ (by simpa [sliceWords, Slice.length, hlen] using hkd)]
        exact hprefix k (by omega) (by omega)
    step with deserialize_loop src buf j (by omega) hprefix' as ⟨dst, hd, hh⟩
    exact ⟨hd.trans hlen, hh⟩
  · simp only [WP.spec_ok, true_and]
    intro j hj
    exact hprefix j (by scalar_tac) hj
termination_by out.length-i.val
decreasing_by scalar_decr_tac

@[step] theorem read_words_spec (src : Slice U8) (out : Slice U64)
    (h : 8 * out.length ≤ src.length) :
    read_words src out ⦃ dst => dst.length = out.length ∧
      sliceWords dst = RFC7693.words (byteValues src) out.length ⦄ := by
  unfold read_words
  step with deserialize_loop src out 0#usize h (by simp) as ⟨dst, hlen, hp⟩
  refine ⟨hlen, ?_⟩
  apply List.ext_getElem
  · simp [RFC7693.words, hlen]
  · intro j hj _
    simpa only [getElem!_pos (sliceWords dst) j hj, RFC7693.words, List.getElem_map, List.getElem_range] using
      hp j (by simpa using hj)

end qum.blake2b
