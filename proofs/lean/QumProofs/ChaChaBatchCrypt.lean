import QumProofs.ChaChaBatch
import QumProofs.Aead
open Aeneas Aeneas.Std Result

namespace qum.chacha

private def wordByte (w : RFC8439.Word) (j : Nat) := w.toNat / 256^j % 256

private theorem xor_word_loop_spec (buf : Slice U8) (start : Usize) (w : U32) (j : Usize)
    (hfit : start.val + 4 ≤ buf.length) :
    xor_word_loop buf start w j ⦃ out => out.length = buf.length ∧ ∀ z < buf.length,
      (bvals out)[z]! = if start.val+j.val ≤ z ∧ z < start.val+4 then
        (bvals buf)[z]! ^^^ wordByte w.bv (z-start.val) else (bvals buf)[z]! ⦄ := by
  unfold xor_word_loop
  split
  · rename_i hj
    iterate 8 step
    have hlen : s.length = buf.length := by simp [Slice.length, s_post, Slice.set_val_eq]
    step with xor_word_loop_spec s start w j1 (by omega) as ⟨out, hout, hv⟩
    refine ⟨hout.trans hlen, ?_⟩
    intro z hz
    rw [hv z (by omega)]
    have hs : bvals s = (bvals buf).set i3.val i5.val := by simp [bvals, s_post, Slice.set_val_eq, List.map_set]
    rw [hs, getElem!_set', bvals_length]
    by_cases he : z = i3.val
    · subst z
      rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
      have hm : (bvals buf)[i3.val]! = i4.val := by
        simp [i4_post, bvals, getElem!_pos, hz]
      rw [hm, i5_post, i2_post, show i3.val-start.val = j.val by omega]
      change i4.val ^^^ (i1.val % 256) = _
      rw [i1_post, i_post, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
      rfl
    · simp only [he, false_and, ↓reduceIte]
      split <;> split <;> first | rfl | omega
  · simp only [WP.spec_ok, true_and]
    intro z hz
    rw [ite_eq_right (by scalar_tac)]
termination_by 4-j.val
decreasing_by scalar_decr_tac

private theorem xor_lane_loop_spec (buf : Slice U8) (base : State) (s : Batch) (l i : Usize)
    (hl : l.val < 16) (hlen : buf.length = 64) :
    xor_lane_loop buf base s l i ⦃ out => out.length = 64 ∧ ∀ z < 64,
      (bvals out)[z]! = if 4*i.val ≤ z then (bvals buf)[z]! ^^^
        wordByte ((laneBase base l.val)[z/4]! + (column s l.val)[z/4]!) (z%4)
        else (bvals buf)[z]! ⦄ := by
  unfold xor_lane_loop
  split
  · rename_i hi
    have hw : i.val < 16 := by scalar_tac
    step*
    step with xor_word_loop_spec buf i3 sum 0#usize (by scalar_tac) as ⟨buf1, hb, hbyte⟩
    step as ⟨i4, ha⟩
    step with xor_lane_loop_spec buf1 base s l i4 hl (by omega) as ⟨out, hout, hv⟩
    refine ⟨hout, ?_⟩
    intro z hz
    rw [hv z hz, hbyte z (by omega)]
    by_cases h : z/4 = i.val
    · rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac),
        h, column_word s _ _ hw hl, ← i1_post, sum_post, i2_post, a_post]
      rw [show z - i3.val = z%4 by scalar_tac]
      rfl
    · have hno : ¬ (i3.val+0 ≤ z ∧ z < i3.val+4) := by omega
      simp only [ite_eq_right hno, show (4*i4.val ≤ z) = (4*i.val ≤ z) by apply propext; omega]
  · simp only [WP.spec_ok, hlen, true_and]
    intro z hz
    rw [ite_eq_right (by scalar_tac)]
termination_by 16-i.val
decreasing_by scalar_decr_tac

private theorem xor_lane_spec (buf : Slice U8) (base : State) (s : Batch) (l : Usize)
    (k n : RFC8439.Bytes) (ctr : Nat) (hl : l.val < 16) (hlen : buf.length = 64)
    (hb : words base = RFC8439.initial k n ctr)
    (hs : column s l.val = RFC8439.rounds 10 (laneBase base l.val)) :
    xor_lane buf base s l ⦃ out => out.length = 64 ∧
      bvals out = RFC8439.xorBlock (RFC8439.block k n (ctr+l.val)) (bvals buf) ⦄ := by
  unfold xor_lane
  step with xor_lane_loop_spec buf base s l 0#usize hl hlen as ⟨out, ho, hv⟩
  refine ⟨ho, List.ext_getElem (by simp [RFC8439.xorBlock, bvals_length, ho, hlen]) ?_⟩
  intro z hz hz'
  have hz64 : z < 64 := by simpa [bvals_length, ho] using hz
  have h := hv z hz64
  have hblock : z < (RFC8439.block k n (ctr+l.val)).length := by simpa [RFC8439.block] using hz64
  simp only [RFC8439.xorBlock, List.getElem_mapIdx, getElem!_pos (RFC8439.block k n (ctr+l.val)) z hblock]
  simpa only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, getElem!_pos (bvals out) z hz,
    getElem!_pos (bvals buf) z (by simpa [bvals_length, hlen] using hz64),
    wordByte, hs, laneBase_initial base k n ctr hb l.val, RFC8439.block,
    List.getElem_map, List.getElem_range] using h

/-- Split the RFC recursion after a whole number of counter blocks. -/
theorem crypt_append_blocks (k n x y : RFC8439.Bytes) (ctr blocks : Nat)
    (hx : x.length = blocks*64) :
    RFC8439.crypt k n ctr (x++y) = RFC8439.crypt k n ctr x ++ RFC8439.crypt k n (ctr+blocks) y := by
  induction blocks generalizing ctr x with
  | zero =>
    have he : x = [] := List.length_eq_zero_iff.mp (by omega)
    subst x
    simp [RFC8439.crypt.eq_def k n ctr []]
  | succ b ih =>
    have hlen : 64 ≤ x.length := by omega
    have hx' : x.isEmpty = false := List.isEmpty_eq_false_iff.mpr (fun h => by simp [h] at hlen)
    have hxy : (x++y).isEmpty = false := by simp [hx']
    rw [RFC8439.crypt.eq_def k n ctr (x++y), RFC8439.crypt.eq_def k n ctr x]
    simp only [hx', hxy, Bool.false_eq_true, ↓reduceIte, List.take_append_of_le_length hlen,
      List.drop_append_of_le_length hlen, ih (x.drop 64) (ctr+1) (by simp; omega), List.append_assoc]
    rw [show ctr+1+b = ctr+(b+1) by omega]

private theorem crypt_one (k n x : RFC8439.Bytes) (ctr : Nat) (hx : x.length = 64) :
    RFC8439.xorBlock (RFC8439.block k n ctr) x = RFC8439.crypt k n ctr x := by
  rw [RFC8439.crypt.eq_def]
  have h : x.isEmpty = false := List.isEmpty_eq_false_iff.mpr (fun h => by simp [h] at hx)
  simp only [h, Bool.false_eq_true, ↓reduceIte, List.take_of_length_le hx.le,
    List.drop_of_length_le hx.le, RFC8439.crypt.eq_def k n (ctr+1) [], List.isEmpty_nil,
    ↓reduceIte, List.append_nil]

/-- Splicing the encrypted subrange preserves the prefix and the pending suffix. -/
private theorem splice (buf sub : Slice U8) (pos stop : Nat) (hbound : stop ≤ buf.length)
    (hsize : pos + sub.length = stop) :
    let updated := buf.setSlice! pos sub.val
    updated.length = buf.length ∧
    (bvals updated).take stop = (bvals buf).take pos ++ bvals sub ∧
    (bvals updated).drop stop = (bvals buf).drop stop := by
  dsimp only
  have h : bvals (buf.setSlice! pos sub.val) =
      ((bvals buf).take pos ++ bvals sub) ++ (bvals buf).drop stop := by
    simp only [bvals, Slice.setSlice!_val]
    rw [setSlice_eq buf.val sub.val pos (by change pos + sub.length ≤ buf.length; omega)]
    simp only [List.map_append, List.map_take, List.map_drop, List.append_assoc]
    rw [show pos+sub.val.length = stop from hsize]
  have hpre : ((bvals buf).take pos ++ bvals sub).length = stop := by
    simp only [List.length_append, List.length_take, bvals_length]; omega
  refine ⟨by simp [Slice.length, Slice.setSlice!_val], ?_, ?_⟩
  · rw [h, ← hpre, List.take_append_length]
  · rw [h, ← hpre, List.drop_append_length, hpre]

private theorem resume_crypt (k n xs block : RFC8439.Bytes) (pos ctr count : Nat)
    (h : block = (xs.drop pos).take (count*64)) (hlen : block.length = count*64) :
    (xs.take pos ++ RFC8439.crypt k n ctr block) ++
        RFC8439.crypt k n (ctr+count) (xs.drop (pos+count*64)) =
      xs.take pos ++ RFC8439.crypt k n ctr (xs.drop pos) := by
  rw [List.append_assoc, ← crypt_append_blocks _ _ _ _ _ _ hlen, h, ← List.drop_drop, List.take_append_drop]

private theorem xor_lanes_spec (buf : Slice U8) (base : State) (s : Batch) (l : Usize)
    (k n : RFC8439.Bytes) (ctr : Nat) (hb : words base = RFC8439.initial k n ctr)
    (hs : ∀ j < 16, column s j = RFC8439.rounds 10 (laneBase base j))
    (hlen : buf.length = 1024) (hl : l.val ≤ 16) :
    xor_batch_loop1 buf base s l ⦃ out => bvals out = (bvals buf).take (l.val*64) ++
      RFC8439.crypt k n (ctr+l.val) ((bvals buf).drop (l.val*64)) ⦄ := by
  unfold xor_batch_loop1
  split
  · rename_i h
    have hlt : l.val < 16 := by scalar_tac
    step as ⟨start, hstart⟩
    step as ⟨stop, hstop⟩
    step as ⟨sub, back, hsub, hsl, hback⟩
    step with xor_lane_spec sub base s l k n ctr hlt (by omega) hb (hs _ hlt) as ⟨sub', hlen', hx⟩
    step as ⟨l', hl'⟩
    have H := splice buf sub' start.val stop.val (by omega) (by omega)
    rw [← hback] at H
    step with xor_lanes_spec (back sub') base s l' k n ctr hb hs (by omega) (by omega) as ⟨out, ho⟩
    rw [ho, show l'.val*64 = stop.val by omega, H.2.1, H.2.2, hx,
      crypt_one _ _ _ _ (by rw [bvals_length]; omega), hstart,
      show stop.val = l.val*64+1*64 by omega, show ctr+l'.val = ctr+l.val+1 by omega]
    apply resume_crypt
    · simp [bvals, hsub, List.slice, List.map_take, List.map_drop, hstop, hstart]
    · rw [bvals_length]; omega
  · have he : l.val = 16 := by scalar_tac
    simp [he, List.take_of_length_le (l := bvals buf) (by rw [bvals_length, hlen] : (bvals buf).length ≤ 16*64),
      List.drop_of_length_le (l := bvals buf) (by rw [bvals_length, hlen] : (bvals buf).length ≤ 16*64),
      RFC8439.crypt.eq_def k n (ctr+16) []]
termination_by 16-l.val
decreasing_by scalar_decr_tac

private theorem xor_batch_spec (buf : Slice U8) (base : State) (s : Batch)
    (k n : RFC8439.Bytes) (ctr : Nat) (hb : words base = RFC8439.initial k n ctr)
    (hlen : buf.length = 1024) :
    xor_batch buf base s ⦃ out _ => bvals out = RFC8439.crypt k n ctr (bvals buf) ⦄ := by
  unfold xor_batch
  step with init_batch_spec as ⟨s1, h1⟩
  step with rounds_batch_spec s1 0#i32 (by decide) (by decide) as ⟨s2, h2⟩
  step with xor_lanes_spec buf base s2 0#usize k n ctr hb
    (by intro l hl; rw [h2 l hl, h1 l hl]) hlen (by decide) as ⟨out, ho⟩
  simpa using ho

private theorem bulk_loop_spec (buf : Slice U8) (base : State) (s : Batch) (pos : Usize)
    (k n : RFC8439.Bytes) (old : Nat) (hb : words base = RFC8439.initial k n old)
    (hmax : buf.length ≤ 65536) (hp : pos.val ≤ buf.length)
    (ha : pos.val % 1024 = 0) (hsize : buf.length % 1024 = 0) :
    crypt_batches_loop0 buf base s pos ⦃ out _ _ => bvals out = (bvals buf).take pos.val ++
      RFC8439.crypt k n (1+pos.val/64) ((bvals buf).drop pos.val) ⦄ := by
  unfold crypt_batches_loop0
  dsimp only
  split
  · have hstop : pos.val+1024 ≤ buf.length := by scalar_tac
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have hctr : i2.val = pos.val/64 := by rw [h2, UScalar.cast_val_eq, h1]; simp [UScalarTy.numBits]; omega
    step as ⟨ctr, hc⟩
    step as ⟨base', he⟩
    have hb' : words base' = RFC8439.initial k n (1+pos.val/64) := by
      rw [he, words, Array.set_val_eq, List.map_set]
      change (words base).set 12 ctr.bv = _
      rw [hb]
      have eq : ctr.bv = BitVec.ofNat 32 (1+pos.val/64) := by
        apply BitVec.eq_of_toNat_eq
        change ctr.val = _; simp; omega
      rw [eq]; rfl
    step as ⟨stop, hend⟩
    step as ⟨sub, back, hsub, hsl, hback⟩
    step with xor_batch_spec sub base' s k n (1+pos.val/64) hb' (by omega) as ⟨sub', s', hx⟩
    have hlen : sub'.length = sub.length := by simpa [bvals_length] using congrArg List.length hx
    have H := splice buf sub' pos.val stop.val (by omega) (by omega)
    rw [← hback] at H
    step with bulk_loop_spec (back sub') base' s' stop k n _ hb' (by omega) (by omega)
      (by omega) (by omega) as ⟨out, _, _, ho⟩
    rw [ho, H.2.1, H.2.2, hx, show 1+stop.val/64 = 1+pos.val/64+16 by omega,
      show stop.val = pos.val+16*64 by omega]
    apply resume_crypt
    · simp [bvals, hsub, List.slice, List.map_take, List.map_drop, hend]
    · rw [bvals_length]; omega
  · have he : pos.val = buf.length := by scalar_tac
    have hf : (bvals buf).length ≤ pos.val := by rw [bvals_length, he]
    simp [List.take_of_length_le hf, List.drop_of_length_le hf, RFC8439.crypt.eq_def k n (1+pos.val/64) []]
termination_by 65536-pos.val
decreasing_by scalar_decr_tac

private theorem wipe_batch_spec (s : Batch) (w : Usize) :
    crypt_batches_loop1 s w ⦃ _ => True ⦄ := by
  unfold crypt_batches_loop1
  split
  · simp only [primitives.wipe_words, bind_ok]
    step*
  · simp
termination_by 16-w.val
decreasing_by scalar_decr_tac

theorem crypt_batches_spec (k : Array U8 32#usize) (n : Array U8 12#usize) (buf : Slice U8)
    (hmax : buf.length ≤ 65536) (hsize : buf.length % 1024 = 0) :
    crypt_batches k n buf ⦃ out => bvals out = RFC8439.crypt (abytes k) (abytes n) 1 (bvals buf) ⦄ := by
  unfold crypt_batches
  step with initial_spec as ⟨base, hb⟩
  step with bulk_loop_spec buf base _ 0#usize _ _ 0 hb hmax (by simp) (by decide) hsize as ⟨out, _, s, ho⟩
  simp only [primitives.wipe_words, bind_ok]
  step with wipe_batch_spec
  simpa using ho

end qum.chacha
