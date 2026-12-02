import QumProofs.MldsaBounds
import QumProofs.MldsaPacking

open Aeneas Aeneas.Std Result

namespace qum.mldsa.sampling

open arith (Coefficients toPoly)

private abbrev Vector := Array Coefficients 8#usize

private theorem bytes_set {n : Usize} (a : Array U8 n) (i : Usize) (x : U8) :
    abytes (a.set i x) = (abytes a).set i.val x.val := by simp [abytes,Array.set_val_eq,List.map_set]

private theorem nonce_bytes (input : Array U8 66#usize) (lo hi : U8) (nonce : Nat)
    (hl : lo.val = nonce % 256) (hh : hi.val = (nonce >>> 8) % 256) :
    abytes ((input.set 64#usize lo).set 65#usize hi) =
      (abytes input).take 64 ++ Fips204.intToBytes 2 nonce := by
  let xs := abytes input
  have hx : xs.length = 66 := by simp [xs,abytes_length]
  have ht : (xs.take 64).length = 64 := by simp [hx]
  have he : xs = xs.take 64 ++ [xs[64]!,xs[65]!] := by
    conv_lhs => rw [← List.take_append_drop 64 xs]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    simp [hx]
  rw [bytes_set,bytes_set]
  change (xs.set 64 lo.val).set 65 hi.val = _
  rw [he,List.set_append_right _ _ (by omega),ht,List.set_append_right _ _ (by omega),ht]
  simp [hl,hh,Fips204.intToBytes,show List.range 2 = [0,1] by decide]
  rfl

private def maskPoly (seed : List Nat) (width upper index : Nat) : Fips204.Poly :=
  Fips204.bitUnpack width upper (Fips202.shake256 (seed ++ Fips204.intToBytes 2 index) (32*width))

private theorem expand_mask_rows (rows : Usize) (gamma : U32) (width nonce : Usize) (out : Vector)
    (input : Array U8 66#usize) (stride : Usize) (bytes : Array U8 640#usize) (row : Usize)
    (hr : rows.val ≤ 7) (hg : gamma.val ≤ 2^19) (hw : 1 ≤ width.val ∧ width.val ≤ 20)
    (hs : stride.val = 32*width.val) (hn : nonce.val + rows.val ≤ Usize.max) :
    expand_mask_loop rows gamma width nonce out input stride bytes row ⦃ v _ _ =>
      ∀ j < rows.val, toPoly v.val[j]! =
        if j < row.val then toPoly out.val[j]! else
          maskPoly ((abytes input).take 64) width.val gamma.val (nonce.val+j) ⦄ := by
  unfold expand_mask_loop
  split
  · rename_i hlt
    have hrow : row.val < rows.val := hlt
    step as ⟨i,hi⟩
    step as ⟨lo,hLo⟩
    step as ⟨in1,hIn1⟩
    have h8 : 8 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h|h <;> simp [h]
    step as ⟨s,sShift,_⟩
    step as ⟨top,hTop⟩
    step as ⟨in2,hIn2⟩
    have hIn : abytes in2 = (abytes input).take 64 ++ Fips204.intToBytes 2 i.val := by
      rw [hIn2,hIn1]
      apply nonce_bytes
      · rw [hLo,UScalar.cast_val_eq]
        rfl
      · rw [hTop,UScalar.cast_val_eq,sShift]
        rfl
    have hPre : (abytes in2).take 64 = (abytes input).take 64 := by
      rw [hIn,List.take_left' (by simp [abytes_length])]
    step as ⟨src,hSrc⟩
    step as ⟨buf,back,hBuf,hLen,hBack⟩
    have hLen' : buf.length = stride.val := by scalar_tac
    step with keccak.shake256_spec src buf as ⟨digest,hD,hAbsorb⟩
    step as ⟨part,hPart,hPartLen⟩
    have hBytes : bvals part = bvals digest := by
      unfold bvals
      rw [hPart,Array.val_to_slice,hBack]
      simp only [List.slice,List.drop_zero,Nat.sub_zero]
      rw [setSlice_eq _ _ _ (by simp only [Nat.zero_add]; rw [← Slice.length,hD,hLen',Array.length_eq]; scalar_tac)]
      simp only [List.take_zero,List.nil_append]
      rw [List.take_left' (hD.trans hLen')]
    have hPartLen' : part.length = 32*width.val := by rw [← bvals_length,hBytes,bvals_length,hD,hLen',hs]
    step as ⟨upper,hUpper⟩
    have hu : upper.val = gamma.val := by
      rw [hUpper,UScalar.hcast_val_eq,Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
    step as ⟨poly,put,_,hPut⟩
    step with codec.bit_unpack_spec part width upper poly hw (by rw [hu]; omega) hPartLen'
      as ⟨polynomial,hPoly⟩
    step as ⟨next,hNext⟩
    step with expand_mask_rows rows gamma width nonce (put polynomial) in2 stride (back digest)
      next hr hg hw hs hn as ⟨v,_,_,hOut⟩
    rename_i j hj
    rw [hOut j hj,hNext,hPre,hPut,get_set out row polynomial j (by scalar_tac)]
    by_cases he : row.val = j
    · subst j
      have hU : upper.val.toNat = gamma.val := by rw [hu]; simp
      simp [hPoly,hU,maskPoly,hBytes,hAbsorb,hSrc,bvals_to_slice,hIn,hLen',hs,hi]
    · have hlt' : j < row.val+1 ↔ j < row.val := by omega
      simp [he,hlt']
  · rename_i hge
    simp only [WP.spec_ok]
    intro j hj
    simp [show j < row.val by scalar_tac]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

/-- FIPS 204 Algorithm 34 uses disjoint two-byte nonce values for the mask polynomials. -/
theorem expand_mask_spec (p : Params) (q : Fips204.Params) (hp : p.Matches q)
    (seed : Array U8 64#usize) (nonce : Usize) (out : Vector)
    (hl : q.l ≤ 7) (hg : q.gamma1 ≤ 2^19) (hw : 1 ≤ q.zWidth ∧ q.zWidth ≤ 20)
    (hn : nonce.val + q.l ≤ Usize.max) :
    expand_mask p seed nonce out ⦃ v =>
      (takeMapped toPoly v q.l).toArray = Fips204.expandMask q (abytes seed) nonce.val ⦄ := by
  have hL : p.l.val = q.l := hp.2.1
  have hG : p.gamma1.val = q.gamma1 := hp.2.2.2.2.1
  have hW : p.z_width.val = q.zWidth := hp.2.2.2.2.2.2.2.2.2.1
  unfold expand_mask
  step as ⟨buf,back,hBuf,hBack⟩
  step as ⟨src,hSrc⟩
  step as ⟨copied,hCopy⟩
  have h : (abytes (back copied)).take 64 = abytes seed := by
    have hSize : src.length = 64 := by rw [hSrc]; simp
    simpa [hSize,hSrc,bvals_to_slice] using
      copied_prefix _ buf copied src back hBuf hBack hCopy (by simp [hSize])
  step as ⟨stride,hStride⟩
  step with expand_mask_rows p.l p.gamma1 p.z_width nonce out (back copied) stride _ 0#usize
    (by omega) (by omega) (by omega) hStride (by omega) as ⟨v,_,_,hV⟩
  step
  step
  step
  step
  apply vector_from_range v q.l nonce.val (maskPoly (abytes seed) q.zWidth q.gamma1) (by omega)
  intro j hj
  simpa only [Nat.not_lt_zero,↓reduceIte,h,hG,hW] using hV j (by omega)

end qum.mldsa.sampling
