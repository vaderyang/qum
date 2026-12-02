import Qum.Funs
import QumProofs.Rfc7693

open Aeneas Aeneas.Std Result

namespace qum.blake2b

def wordValues {n : Usize} (a : Array U64 n) : List RFC7693.Word := a.val.map U64.bv
def byteValues (b : Slice U8) : RFC7693.Bytes := b.val.map U8.bv

@[simp] theorem wordValues_length {n : Usize} (a : Array U64 n) :
    (wordValues a).length = n.val := by simp [wordValues]
@[simp] theorem byteValues_length (b : Slice U8) :
    (byteValues b).length = b.length := by simp [byteValues, Slice.length]
@[simp] theorem wordValues_set {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) :
    wordValues (a.set i x) = (wordValues a).set i.val x.bv := by
  simp [wordValues, Array.set_val_eq, List.map_set]

@[simp] theorem wordValues_get {n : Usize} (a : Array U64 n) (j : Nat) (hj : j < n.val) :
    (wordValues a)[j]! = (a.val[j]'(by simpa using hj)).bv := by
  rw [wordValues, getElem!_pos _ _ (by simpa using hj), List.getElem_map]

theorem index_word {n : Usize} (a : Array U64 n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i ⦃ x => x.bv = (wordValues a)[i.val]! ⦄ := by
  step
  rw [x_post, wordValues_get _ _ hi]

theorem update_word {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (hi : i.val < n.val) :
    Array.update a i x ⦃ out => wordValues out = (wordValues a).set i.val x.bv ⦄ := by
  step
  simp [out_post]

@[simp] theorem add_bv (a b : U64) :
    (core.num.U64.wrapping_add a b).bv = a.bv + b.bv := rfl
@[simp] theorem xor_bv (a b : U64) : (a ^^^ b : U64).bv = a.bv ^^^ b.bv := rfl
@[simp] theorem rotate_bv (a : U64) (n : U32) :
    (core.num.U64.rotate_right a n).bv = a.bv.rotateRight n.val := rfl

theorem iv_values : wordValues IV = RFC7693.iv := by
  simp [IV, wordValues, RFC7693.iv]

@[step] theorem mix_spec (v : Array U64 16#usize) (a b c d : Usize) (x y : U64)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    mix v a b c d x y ⦃ out => wordValues out =
      RFC7693.mix (wordValues v) a.val b.val c.val d.val x.bv y.bv ⦄ := by
  unfold mix
  simp only [lift, bind_ok]
  repeat (first | step with index_word | step with update_word)
  simp_all only [RFC7693.mix, add_bv, xor_bv, rotate_bv]
  rfl

private theorem sigma_values :
    SIGMA.val.map (fun row => row.val.map (fun x => x.val)) = RFC7693.sigma := by
  simp [SIGMA, RFC7693.sigma]

private theorem sigma_bound (i : Fin 10) (j : Fin 16) :
    (RFC7693.sigma[i.val]!)[j.val]! < 16 := by decide +revert

private theorem sigma_spec (i : Usize) (hi : i.val < 10) :
    Array.index_usize SIGMA i ⦃ s =>
      s.val.map (fun x => x.val) = RFC7693.sigma[i.val]! ⦄ := by
  step
  have he := congrArg (fun l : List (List Nat) => l[i.val]!) sigma_values
  rw [getElem!_pos _ _ (by simpa using hi), List.getElem_map] at he
  simpa only [s_post] using he

private theorem schedule_index (r : Nat) (row : Array Usize 16#usize)
    (hr : r < 10) (hrow : row.val.map (fun x => x.val) = RFC7693.sigma[r]!)
    (j : Usize) (hj : j.val < 16) :
    Array.index_usize row j ⦃ key => key.val = (RFC7693.sigma[r]!)[j.val]! ∧ key.val < 16 ⦄ := by
  step
  have he := congrArg (fun l : List Nat => l[j.val]!) hrow
  rw [getElem!_pos _ _ (by simpa using hj), List.getElem_map] at he
  refine ⟨by simpa [key_post] using he, ?_⟩
  rw [key_post, he]
  exact sigma_bound ⟨r, hr⟩ ⟨j.val, hj⟩

attribute [local irreducible] RFC7693.mix

set_option maxHeartbeats 1500000 in
@[step] theorem round_spec (v m : Array U64 16#usize) (r : Usize) :
    round v m r ⦃ out => wordValues out =
      RFC7693.round (wordValues m) (wordValues v) r.val ⦄ := by
  unfold round
  step as ⟨i, hi⟩
  have hi' : i.val < 10 := by scalar_tac
  step with sigma_spec i hi' as ⟨s, hs⟩
  have lookup := schedule_index i.val s hi' hs
  repeat (first | step with lookup | step with index_word | step)
  simp_all only [RFC7693.round]

private theorem rounds_spec (m v : Array U64 16#usize) (r : Usize) :
    compress_loop m v r ⦃ out =>
      wordValues out = RFC7693.rounds (wordValues m) (wordValues v) r.val (12-r.val) ⦄ := by
  unfold compress_loop
  split
  · step with round_spec as ⟨v1, hv⟩
    step as ⟨r1, hr⟩
    step with rounds_spec m v1 r1 as ⟨out, ho⟩
    rw [show 12-r.val = (12-r1.val)+1 by scalar_tac, RFC7693.rounds, ho, hv, hr]
  · simp [show 12-r.val = 0 by scalar_tac, RFC7693.rounds]
termination_by 12-r.val
decreasing_by scalar_decr_tac

private theorem stateWords (h : Array U64 8#usize) :
    wordValues h = [(wordValues h)[0]!, (wordValues h)[1]!, (wordValues h)[2]!, (wordValues h)[3]!,
      (wordValues h)[4]!, (wordValues h)[5]!, (wordValues h)[6]!, (wordValues h)[7]!] := by
  calc
    wordValues h = (List.range 8).map (fun j => (wordValues h)[j]!) := by
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp only [List.getElem_map, List.getElem_range, getElem!_pos (wordValues h) j hj]
    _ = _ := rfl

@[step] private theorem work_vector_spec (h : Array U64 8#usize) (count : U128) (last : Bool) :
    work_vector h count last ⦃ out => wordValues out = RFC7693.workVector (wordValues h) count.val last ⦄ := by
  have high : (count.bv >>> 64).setWidth 64 = BitVec.ofNat 64 (count.val / 2^64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  cases last <;> unfold work_vector
  all_goals simp only [Bool.false_eq_true, reduceIte, ite_true, lift, bind_ok]
  all_goals repeat (first | step with index_word | step)
  all_goals
    simp_all only [wordValues, Array.make_val, List.map_cons, List.map_nil,
      xor_bv, UScalar.cast_bv_eq, UScalarTy.U64_numBits_eq]
    rw [show h.val.map U64.bv = wordValues h from rfl, stateWords h]
    simp [RFC7693.workVector, RFC7693.iv, IV, *]

@[step] private theorem feed_forward_spec (h : Array U64 8#usize) (v : Array U64 16#usize) :
    feed_forward h v ⦃ out => wordValues out = RFC7693.feedForward (wordValues h) (wordValues v) ⦄ := by
  unfold feed_forward
  simp only [lift, bind_ok]
  repeat (first | step with index_word)
  simp only [wordValues, Array.make_val, List.map_cons, List.map_nil, xor_bv, *]
  rfl

@[step] theorem compress_spec (h : Array U64 8#usize) (m : Array U64 16#usize)
    (count : U128) (last : Bool) :
    compress h m count last ⦃ out =>
      wordValues out = RFC7693.compress (wordValues h) (wordValues m) count.val last ⦄ := by
  unfold compress
  step with work_vector_spec as ⟨v, hv⟩
  step with rounds_spec as ⟨v1, hv1⟩
  step with feed_forward_spec as ⟨out, ho⟩
  simp [primitives.wipe_lanes, RFC7693.compress, ho, hv1, hv]

end qum.blake2b
