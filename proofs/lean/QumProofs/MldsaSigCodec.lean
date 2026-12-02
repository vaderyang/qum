import QumProofs.MldsaHintPack

open Aeneas Aeneas.Std Result

namespace qum.mldsa.codec

open arith (toPoly)
open qum.mldsa.sampling (takeMapped)

private abbrev Hints := Array (Array U8 256#usize) 8#usize

private theorem encode_responses (rows : Usize) (gamma : U32) (base width : Usize)
    (z : PolyVector) (dst : Slice U8) (stride i : Usize) (hr : rows.val ≤ 8) (hi : i.val ≤ rows.val)
    (hg : gamma.val ≤ 524288) (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hs : stride.val = 32*width.val)
    (hLen : base.val+stride.val*rows.val ≤ dst.length)
    (hz : FitsCoefficients z rows.val width.val gamma.val) :
    sig_encode_loop rows gamma base width z dst stride i ⦃ out =>
      out.length = dst.length ∧
      (bvals out).take (base.val+stride.val*rows.val) =
        (bvals dst).take (base.val+stride.val*i.val) ++
          ((takeMapped toPoly z rows.val).drop i.val).flatMap (Fips204.bitPack width.val gamma.val) ⦄ := by
  unfold sig_encode_loop
  split
  · rename_i hit
    have hRow : i.val < rows.val := hit
    have hR := Nat.mul_le_mul_left stride.val (show i.val+1 ≤ rows.val by omega)
    rw [Nat.mul_succ] at hR
    step as ⟨offset,hOffset⟩
    step as ⟨start,hStart⟩
    step as ⟨p,hP⟩
    have hPoly : p = z.val[i.val]! := vector_value _ _ (by omega) _ hP
    obtain ⟨hCan,hCoeffs⟩ := hz i.val hRow
    step as ⟨upper,hUpper⟩
    have hU : upper.val = gamma.val := by rw [hUpper,UScalar.hcast_val_eq,Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
    step as ⟨stop,hStop⟩
    step as ⟨buf,back,_,hBuf,hBack⟩
    have hBuf' : buf.length = 32*width.val := by rw [hBuf,← hs,hStop]; omega
    step with bit_pack_spec p width upper buf hw (hPoly ▸ hCan) (by simpa [hPoly,hU] using hCoeffs)
      (by rw [hU]; omega) hBuf' as ⟨pack,hPack,hEncoded⟩
    step as ⟨next,hNext⟩
    have hWrite : (back pack).length = dst.length ∧
        (bvals (back pack)).take stop.val = (bvals dst).take start.val ++ bvals pack := by
      rw [hBack]
      exact write_slice _ _ _ _ (by omega) (by rw [hStop,hStart,hOffset,Nat.mul_comm i.val]; omega) (hPack.trans hBuf)
    have hDec := usize_successor_decreases _ _ hNext
    step with encode_responses rows gamma base width z (back pack) stride next hr (by omega) hg hw hs
      (by rw [hWrite.1]; exact hLen) hz as ⟨out,hOut,hSpec⟩
    refine ⟨hOut.trans hWrite.1,?_⟩
    have hEnd : base.val+stride.val*next.val = stop.val := by
      rw [hNext,Nat.mul_succ,hStop,hStart,hOffset,Nat.mul_comm i.val]
      omega
    have hLo : start.val = base.val+stride.val*i.val := by rw [hStart,hOffset,Nat.mul_comm i.val]
    rw [hSpec,hEnd,hWrite.2,hEncoded,hPoly,hU,Int.toNat_natCast,hLo,hNext,rest_polys _ _ _ hRow hr]
    simp [List.append_assoc]
  · rename_i hStop
    have he : i.val = rows.val := by scalar_tac
    have hNil : (takeMapped toPoly z rows.val).drop rows.val = [] := by
      apply List.drop_eq_nil_of_le
      simp [takeMapped]
    simp [he,hNil]
termination_by Usize.max - i.val
decreasing_by (simp_wf; assumption)

/-- The accepted signature is the commitment, encoded responses, and the
    canonical encoding of all hint rows. -/
theorem sig_encode_spec (p : Params) (ref : Fips204.Params) (hp : p.Matches ref)
    (commitment : Slice U8) (z : PolyVector) (h : Hints) (sig : Slice U8)
    (hk : p.k.val ≤ 8) (hl : p.l.val ≤ 7) (hg : p.gamma1.val ≤ 524288) (ho : p.omega.val < 256)
    (hw : 1 ≤ p.z_width.val ∧ p.z_width.val ≤ 20)
    (hc : commitment.length = p.commitment_len.val) (hLen : sig.length = ref.sigLen)
    (hz : FitsCoefficients z p.l.val p.z_width.val p.gamma1.val)
    (hb : ∀ i < p.k.val, ∀ x ∈ h.val[i]!.val, x.val ≤ 1)
    (hWeight : (hintsAt h p.k.val).foldl (fun n row => row.foldl (· + ·) n) 0 ≤ p.omega.val) :
    sig_encode p commitment z h sig ⦃ out => out.length = sig.length ∧
      bvals out = Fips204.sigEncode ref (bvals commitment)
        (takeMapped toPoly z p.l.val).toArray (hintsAt h p.k.val) ⦄ := by
  have hC := hp.2.2.2.2.2.2.2.1
  have hG := hp.2.2.2.2.1
  have hO := hp.2.2.2.2.2.2.1
  have hW := hp.2.2.2.2.2.2.2.2.2.1
  have hSize : sig.length = p.commitment_len.val+(32*p.z_width.val)*p.l.val+p.omega.val+p.k.val := by
    rw [hLen,Fips204.Params.sigLen,hC,hW,hp.2.1,hO,hp.1]
    ring
  unfold sig_encode
  step with copy_slice sig 0#usize commitment (by rw [hc,hSize]; scalar_tac) as ⟨copied,hPrefix,hP⟩
  have hFirst : (bvals copied).take p.commitment_len.val = bvals commitment := by
    rw [hP]
    simp only [show (0#usize).val = 0 by rfl,List.take_zero,List.nil_append,Nat.zero_add,hc]
    apply List.take_left'
    rw [bvals_length,hc]
  step as ⟨stride,hStride⟩
  step with encode_responses p.l p.gamma1 p.commitment_len p.z_width z copied stride 0#usize
    (by omega) (Nat.zero_le _) hg hw hStride (by rw [hPrefix,hSize,hStride]; omega) hz
    as ⟨responses,hResponses,hR⟩
  have hs : p.commitment_len.val+p.l.val*stride.val ≤ sig.length := by
    rw [hSize,hStride,Nat.mul_comm p.l.val]
    omega
  have hMax : sig.length ≤ Usize.max := sig.property
  step as ⟨n,hN⟩
  step as ⟨start,hStart⟩
  have hAt : start.val = p.commitment_len.val+stride.val*p.l.val := by rw [hStart,hN,Nat.mul_comm p.l.val]
  have hs : start.val ≤ responses.length := by rw [hAt,hResponses,hPrefix,hSize,hStride]; omega
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
    { start := start } responses hs as ⟨buf,back,_,hBuf,hBack⟩
  have hBuffer : buf.length = p.omega.val+p.k.val := by
    rw [hBuf,hAt,hResponses,hPrefix,hSize,hStride]; omega
  step with hint_bit_pack_spec p ref hp h buf hk ho hBuffer hb
    (by rw [hint_indices_weight h p.k.val hk hb]; exact hWeight) as ⟨packed,hPacked,hBytes⟩
  have hB := hBack packed
  refine ⟨by rw [Slice.length,hB,List.length_setSlice!]; exact hResponses.trans hPrefix,?_⟩
  have hEnd : start.val+packed.length = responses.length := by rw [hPacked,hBuf]; omega
  have hField : bvals (back packed) = (bvals responses).take start.val ++ bvals packed := by
    rw [bvals,hB,List.map_setSlice!,← bvals,← bvals,
      setSlice_eq _ _ _ (by rw [bvals_length,bvals_length,hEnd])]
    simp [bvals_length,hEnd,List.drop_eq_nil_of_le]
  rw [hField,hAt,hR,hBytes]
  simp [Fips204.sigEncode,hFirst,hW,hG,List.append_assoc]

end qum.mldsa.codec
