import QumProofs.Stream
import QumProofs.Rfc8439Bytes
open Aeneas Aeneas.Std Result

namespace qum.chacha

abbrev State := Array U32 16#usize
def words (s : State) : RFC8439.State := s.val.map U32.bv

@[step] theorem quarter_spec (s : State) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    quarter s a b c d ⦃ out => words out = RFC8439.quarter (words s) a.val b.val c.val d.val ⦄ := by
  have ga : a.val < s.val.length := by simpa using ha
  have gb : b.val < s.val.length := by simpa using hb
  have gc : c.val < s.val.length := by simpa using hc
  have gd : d.val < s.val.length := by simpa using hd
  unfold quarter mix
  simp only [lift, bind_ok]
  step*
  simp_all [words, RFC8439.quarter, Array.set_val_eq, List.map_set]
  rfl

attribute [local irreducible] RFC8439.quarter

@[step] theorem double_round_spec (s : State) :
    double_round s ⦃ out => words out = RFC8439.doubleRound (words s) ⦄ := by
  unfold double_round
  step*
  rw [out_post, s7_post, s6_post, s5_post, s4_post, s3_post, s2_post, s1_post]
  rfl

theorem rounds_spec (s : State) (i : I32) (hi : 0 ≤ i.val) (hb : i.val ≤ 10) :
    block_loop s i ⦃ out => words out = RFC8439.rounds (10-i.val.toNat) (words s) ⦄ := by
  unfold block_loop
  split
  · rename_i hlt
    step with double_round_spec as ⟨s', hs⟩
    step as ⟨i', hi'⟩
    step with rounds_spec s' i' (by scalar_tac) (by scalar_tac) as ⟨t, ht⟩
    rw [show 10-i.val.toNat = (10-i'.val.toNat)+1 by scalar_tac, RFC8439.rounds, ← hs, ht]
  · simp [show 10-i.val.toNat = 0 by scalar_tac, RFC8439.rounds]
termination_by 10-i.val.toNat
decreasing_by scalar_decr_tac

@[step] theorem load32_spec (b : Slice U8) (i : Usize) (h : i.val+4 ≤ b.length) :
    load32 b i ⦃ w => w.bv = RFC8439.wordAt (bvals b) i.val ⦄ := by
  unfold load32
  step*
  apply BitVec.eq_of_toNat_eq
  have he : ((bvals b).drop i.val).take 4 = [i1.val, i3.val, i5.val, i7.val] := by
    apply List.ext_getElem
    · simp [bvals, Slice.length] at h ⊢; omega
    · intro j hj hg
      have : j < 4 := by simpa using hg
      interval_cases j <;> simp_all [bvals]
  rw [RFC8439.wordAt, he, BitVec.toNat_ofNat]
  change _ = _ % 4294967296
  rw [Nat.mod_eq_of_lt]
  · change (BitVec.fromLEBytes [i1.bv, i3.bv, i5.bv, i7.bv]).toNat = _
    rw [RFC8439.le_fromLEBytes]; rfl
  · simp only [RFC8439.le]; scalar_tac

@[step] theorem initial_spec (k : Array U8 32#usize) (n : Array U8 12#usize) (counter : U32) :
    initial k n counter ⦃ out => words out = RFC8439.initial (abytes k) (abytes n) counter.val ⦄ := by
  unfold initial
  simp only [lift, bind_ok]
  step*
  simp_all [words, RFC8439.initial, bvals_to_slice]

private def byteAt (s t : RFC8439.State) (i : Nat) :=
  (s[i/4]! + t[i/4]!).toNat / 256^(i%4) % 256

private theorem serialize_loop_spec (s t : State) (out : Array U8 64#usize) (i : Usize)
    (hp : ∀ j < i.val, (abytes out)[j]! = byteAt (words s) (words t) j) :
    serialize_loop s t out i ⦃ v => ∀ j < 64, (abytes v)[j]! = byteAt (words s) (words t) j ⦄ := by
  unfold serialize_loop
  split
  · rename_i hh
    step*
    case hp =>
      intro j hj
      have hj64 : j < 64 := by scalar_tac
      have hs : i.val / 4 < s.val.length := by simp; scalar_tac
      have ht : i.val / 4 < t.val.length := by simp; scalar_tac
      rw [a_post, abytes, Array.set_val_eq, List.map_set, getElem!_pos _ _ (by simpa using hj64)]
      by_cases he : j = i.val
      · subst j
        rw [List.getElem_set_self]
        rw [i8_post]
        change i7.val % 256 = _
        rw [i7_post, i6_post, i5_post, i4_post, i2_post, i3_post]
        simp only [i1_post]
        unfold byteAt
        simp only [words, getElem!_pos (s.val.map U32.bv) (i.val/4) (by simpa using hs),
          getElem!_pos (t.val.map U32.bv) (i.val/4) (by simpa using ht), List.getElem_map,
          Nat.shiftRight_eq_div_pow, Nat.pow_mul]
        rfl
      · rw [List.getElem_set_ne (by omega)]
        have h := hp j (by scalar_tac)
        rw [getElem!_pos (abytes out) j (by simpa [abytes] using hj64)] at h
        exact h
  · simp only [WP.spec_ok]; intro j hj; apply hp; scalar_tac
termination_by 64-i.val
decreasing_by scalar_decr_tac

@[step] theorem block_spec (k : Array U8 32#usize) (n : Array U8 12#usize) (counter : U32) :
    block k n counter ⦃ out => abytes out = RFC8439.block (abytes k) (abytes n) counter.val ⦄ := by
  unfold block serialize
  step with initial_spec as ⟨s, hs⟩
  step with rounds_spec s 0#i32 (by decide) (by decide) as ⟨t, ht⟩
  step with serialize_loop_spec s t _ 0#usize (by simp) as ⟨out, ho⟩
  simp only [primitives.wipe_words, bind_ok, WP.spec_ok]
  apply List.ext_getElem
  · simp [abytes, RFC8439.block]
  · intro j hj _
    have h64 : j < 64 := by simpa [abytes] using hj
    simpa only [getElem!_pos (abytes out) j hj, byteAt, hs, ht, RFC8439.block, List.getElem_map,
      List.getElem_range] using ho j h64

end qum.chacha
