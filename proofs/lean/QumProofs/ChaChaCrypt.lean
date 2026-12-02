import QumProofs.ChaChaBatchCrypt
open Aeneas Aeneas.Std Result

namespace qum.chacha

private theorem xor_loop_spec (stream : Array U8 64#usize) (m : Slice U8) (orig : List Nat)
    (i : Usize) (hm : m.length ≤ 64)
    (inv : ∀ j < m.length, (abytes stream)[j]! =
      if j < i.val then (bvals m)[j]! ^^^ orig[j]! else orig[j]!) :
    xor_prefix_loop stream m i ⦃ out =>
      (abytes out).take m.length = RFC8439.xorBlock orig (bvals m) ⦄ := by
  unfold xor_prefix_loop
  dsimp only
  split
  · rename_i hi
    have hi' : i.val < m.val.length := by scalar_tac
    step; step; step; step; step
    apply xor_loop_spec a m orig i5 hm
    ·
      intro j hj
      have h64 : j < 64 := by omega
      have hh := inv j hj
      rw [a_post, abytes, Array.set_val_eq, List.map_set,
        getElem!_pos (List.set _ _ _) _ (by simp; omega)]
      by_cases he : j = i.val
      · subst j
        simp only [List.getElem_set_self, ite_eq_right (Nat.lt_irrefl _)] at hh ⊢
        rw [ite_eq_left (by scalar_tac), i4_post, i3_post, i2_post]
        have hmj : (bvals m)[i.val]! = m.val[i.val].val := by
          simp [bvals, List.getElem?_eq_getElem hi']
        have his : i.val < stream.val.length := by simpa using h64
        have hsj : (abytes stream)[i.val]! = stream.val[i.val].val := by
          simp [abytes, List.getElem?_eq_getElem (show i.val < stream.val.length by simp; omega)]
        rw [← hh, hsj, hmj, Nat.xor_comm]; rfl
      · rw [List.getElem_set_ne (by omega), List.getElem_map]
        have : (j < i5.val) = (j < i.val) := by apply propext; scalar_tac
        simp only [this]
        simpa [abytes, List.getElem?_eq_getElem (show j < stream.val.length by simp; omega)] using hh
  · simp only [WP.spec_ok]
    apply List.ext_getElem
    · simp [abytes, RFC8439.xorBlock, bvals_length]; omega
    · intro j hj hj'
      have hmj : j < m.length := by simpa [RFC8439.xorBlock, bvals_length] using hj'
      have hh := inv j hmj
      rw [ite_eq_left (by scalar_tac)] at hh
      simpa only [List.getElem_take, RFC8439.xorBlock, List.getElem_mapIdx,
        getElem!_pos (abytes stream) j (by simp [abytes]; omega),
        getElem!_pos (bvals m) j (by simpa [bvals_length] using hmj)] using hh
termination_by m.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem xor_prefix_spec (s : Array U8 64#usize) (m : Slice U8) (h : m.length ≤ 64) :
    xor_prefix s m ⦃ out => (abytes out).take m.length = RFC8439.xorBlock (abytes s) (bvals m) ⦄ := by
  apply xor_loop_spec _ _ _ _ h
  simp

private theorem crypt_loop_spec (k : Array U8 32#usize) (n : Array U8 12#usize) (m : Slice U8)
    (out : alloc.vec.Vec U8) (pos : Usize) (ctr : Nat) (hm : m.length ≤ 65536)
    (hp : pos.val ≤ m.length) (hl : out.val.length = pos.val)
    (hc : pos.val < m.length → pos.val = (ctr-1)*64 ∧ 0 < ctr) :
    crypt_loop k n m out pos ⦃ r => vbytes r = vbytes out ++
      RFC8439.crypt (abytes k) (abytes n) ctr ((bvals m).drop pos.val) ⦄ := by
  unfold crypt_loop
  dsimp only
  split
  · rename_i hlt
    have hpos : pos.val < m.length := by scalar_tac
    obtain ⟨hctr,hcpos⟩ := hc hpos
    have hcast : (UScalar.cast .U32 (Usize.ofNat (pos.val/64) (by scalar_tac))).val = pos.val/64 := by
      simp [UScalar.cast_val_eq, UScalarTy.numBits]; omega
    step*
    case h => scalar_tac
    step with extend_spec out s1 (by simp [Slice.length] at *; scalar_tac) as ⟨out1, ho1⟩
    simp only [lift, bind_ok, primitives.wipe_bytes, Array.to_slice_mut]
    have hcount : count.val = min 64 (m.length-pos.val) := by scalar_tac
    have hi5 : i5.val = pos.val + count.val := i5_post
    have h₁ : bvals s = ((bvals m).drop pos.val).take 64 := by
      simp only [bvals, s_post, List.slice, List.map_take, List.map_drop, hi5, Nat.add_sub_cancel_left]
      rw [hcount, ← List.take_take]
      congr 1
      apply List.take_of_length_le
      simp [Slice.length]
    have h₂ : bvals s1 = (abytes stream1).take count.val := by simp [bvals, s1_post, List.slice, abytes, List.map_take]
    have hslen : s.length = count.val := by scalar_tac
    have hout : out1.val.length = i5.val := by
      have h := congrArg List.length ho1
      simpa [vbytes, h₂, abytes, hi5, hl, Nat.min_eq_left (show count.val ≤ 64 by omega)] using h
    step with crypt_loop_spec k n m out1 i5 (ctr+1) hm (by omega) hout
      (by intro; constructor <;> omega) as ⟨res, hres⟩
    rw [hres, ho1, List.append_assoc, h₂, ← hslen, stream1_post, h₁, stream_post]
    conv_rhs => rw [RFC8439.crypt, ite_eq_right (by simp [bvals_length]; omega)]
    have hcounter : counter.val = ctr := by scalar_tac
    rw [hcounter, List.drop_drop]
    by_cases hfull : 64 ≤ m.length-pos.val
    · rw [hi5, hcount, Nat.min_eq_left hfull]
    · have he : i5.val = m.length := by omega
      rw [he, @List.drop_of_length_le _ m.length (bvals m) (by simp [bvals_length]),
        @List.drop_of_length_le _ (pos.val+64) (bvals m) (by rw [bvals_length]; omega)]
  · have he : pos.val = m.length := by scalar_tac
    rw [List.drop_of_length_le (by rw [bvals_length]; omega), RFC8439.crypt]
    simp
termination_by m.length-pos.val
decreasing_by scalar_decr_tac

@[step] theorem crypt_spec (k : Array U8 32#usize) (n : Array U8 12#usize) (m : Slice U8)
    (hm : m.length ≤ 65536) :
    crypt k n m ⦃ r => vbytes r = RFC8439.crypt (abytes k) (abytes n) 1 (bvals m) ⦄ := by
  unfold crypt
  dsimp only
  step as ⟨cap, _⟩
  step as ⟨groups, hg⟩
  step as ⟨pos, hp⟩
  have hpos : pos.val ≤ m.length := by scalar_tac
  step as ⟨part, hpre, hplen⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 cap) part (by simp [alloc.vec.Vec.with_capacity]) as ⟨out, ho⟩
  have hbytes : vbytes out = (bvals m).take pos.val := by
    rw [ho]
    simp [vbytes, alloc.vec.Vec.with_capacity, bvals, hpre, List.slice, List.map_take]
  have hlen : out.val.length = pos.val := by
    simpa [vbytes, bvals, Nat.min_eq_left hpos] using congrArg List.length hbytes
  have advance : (if pos != 0#usize then do
      let (sl, back) ← lift (alloc.vec.Vec.deref_mut out)
      let enc ← crypt_batches k n sl
      ok (back enc) else ok out) ⦃ v => vbytes v =
        RFC8439.crypt (abytes k) (abytes n) 1 ((bvals m).take pos.val) ⦄ := by
    split
    · simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
      step with crypt_batches_spec k n out.slice (by change out.val.length ≤ 65536; omega)
        (by change out.val.length % 1024 = 0; omega) as ⟨enc, he⟩
      change bvals enc = _
      rw [he, ← hbytes]; rfl
    · rename_i hz
      have he : pos = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
      simp [he, hbytes, RFC8439.crypt.eq_def _ _ 1 []]
  step with advance as ⟨v, hv⟩
  have hl : v.val.length = pos.val := by
    simpa [vbytes, bvals, Nat.min_eq_left hpos] using congrArg List.length hv
  step with crypt_loop_spec k n m v pos (1+groups.val*16) hm hpos hl
    (by intro; constructor <;> omega) as ⟨r, hr⟩
  rw [hr, hv, ← crypt_append_blocks _ _ _ _ _ (groups.val*16) (by rw [List.length_take, bvals_length, Nat.min_eq_left hpos]; omega),
    List.take_append_drop]

end qum.chacha
