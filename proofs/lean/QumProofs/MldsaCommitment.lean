import QumProofs.MldsaKeyCodec

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Canonical toPoly)
open qum.mldsa.sampling (takeMapped)

private theorem take_written {n : Usize} (a updated : Array U8 n) (src : Slice U8) (lo hi : Nat)
    (h : updated.val = a.val.setSlice! lo src.val) (hl : src.length = hi-lo)
    (hle : lo ≤ hi) (hb : hi ≤ n.val) :
    (abytes updated).take hi = (abytes a).take lo ++ bvals src := by
  have he : abytes updated = (abytes a).setSlice! lo (bvals src) := by
    simp [abytes,bvals,h,map_setSlice]
  rw [he,setSlice_eq _ _ _ (by rw [abytes_length,bvals_length,hl]; omega)]
  apply List.take_left'
  simp only [List.length_append,List.length_take,abytes_length,bvals_length,hl,Nat.min_eq_left (by omega : lo ≤ n.val)]
  omega

private theorem commitment_loop (rows width : Usize) (w1 : PolyVector) (input : Array U8 1088#usize)
    (stride row : Usize) (hk : rows.val ≤ 8) (hi : row.val ≤ rows.val)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hs : stride.val = 32*width.val)
    (hLen : 64+stride.val*rows.val ≤ 1088)
    (hFit : ∀ j < rows.val, Canonical w1.val[j]! ∧ ∀ x ∈ w1.val[j]!.val, x.val < 2^width.val) :
    commitment_hash_loop rows width w1 input stride row ⦃ buf =>
      (abytes buf).take (64+stride.val*rows.val) =
        (abytes input).take (64+stride.val*row.val) ++
          ((takeMapped toPoly w1 rows.val).drop row.val).flatMap (Fips204.simpleBitPack width.val) ⦄ := by
  unfold commitment_hash_loop
  split
  · rename_i hlt
    have hj : row.val < rows.val := hlt
    have hBound := Nat.mul_le_mul_left stride.val (show row.val+1 ≤ rows.val by omega)
    rw [Nat.mul_succ] at hBound
    step as ⟨off,hOff⟩
    step as ⟨start,hStart⟩
    step as ⟨poly,hPoly⟩
    have hP : poly = w1.val[row.val]! := vector_value w1 row (by omega) poly hPoly
    obtain ⟨hCan,hF⟩ := hFit _ hj
    rw [← hP] at hCan hF
    step as ⟨endPos,hEnd⟩
    step as ⟨buf,back,_,hSize,hBack⟩
    have hB : buf.length = 32*width.val := by rw [hSize,hEnd,← hs]; omega
    step with codec.simple_bit_pack_spec poly width buf hw hCan hF hB as ⟨packed,hl,hData⟩
    step as ⟨next,hNext⟩
    step with commitment_loop rows width w1 (back packed) stride next hk (by omega) hw hs hLen hFit
      as ⟨output,hOut⟩
    have hE : endPos.val = 64+stride.val*next.val := by rw [hNext,Nat.mul_succ]; scalar_tac
    have hS : start.val = 64+stride.val*row.val := by scalar_tac
    have hWrite := take_written input (back packed) packed start.val endPos.val (hBack packed)
      (hl.trans hSize) (by omega) (by scalar_tac)
    rw [hOut,← hE,hWrite,hS,hData,hP,hNext,rest_polys _ _ _ hj hk,List.flatMap_cons]
    simp [List.append_assoc]
  · rename_i hge
    have he : row.val = rows.val := by scalar_tac
    have hd : (takeMapped toPoly w1 rows.val).drop row.val = [] := by
      apply List.drop_eq_nil_of_le
      simp [takeMapped,he]
    simp only [WP.spec_ok]
    rw [hd,he,List.flatMap_nil,List.append_nil]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

/-- Algorithm 28's encoded high bits are hashed with the message digest. -/
theorem commitment_hash_spec (p : Params) (ref : Fips204.Params) (hp : p.Matches ref)
    (mu : Array U8 64#usize) (w1 : PolyVector) (out : Array U8 64#usize)
    (hk : ref.k ≤ 8) (hw : 1 ≤ ref.w1Width ∧ ref.w1Width ≤ 20)
    (hLen : 64+32*ref.w1Width*ref.k ≤ 1088) (hc : ref.cLen ≤ 64)
    (hFit : ∀ j < ref.k, Canonical w1.val[j]! ∧ ∀ x ∈ w1.val[j]!.val, x.val < 2^ref.w1Width) :
    commitment_hash p mu w1 out ⦃ result =>
      (abytes result).take ref.cLen =
        Fips204.commitmentHash ref (abytes mu) (takeMapped toPoly w1 ref.k).toArray ⦄ := by
  have hK : p.k.val = ref.k := hp.1
  have hW : p.w1_width.val = ref.w1Width := hp.2.2.2.2.2.2.2.2.2.2
  have hC : p.commitment_len.val = ref.cLen := hp.2.2.2.2.2.2.2.1
  unfold commitment_hash
  step as ⟨buf,back,hd,hb⟩
  step as ⟨digest,hDigest⟩
  step as ⟨copied,hCopy⟩
  have hCopyBytes : (abytes (back copied)).take 64 = abytes mu := by
    have ht : digest.length = 64 := by rw [hDigest]; simp
    simpa [ht,hDigest,bvals_to_slice] using
      sampling.copied_prefix _ buf copied digest back hd hb hCopy (by simp [ht])
  step as ⟨stride,hStride⟩
  have hR : 64+stride.val*p.k.val ≤ 1088 := by simpa only [hStride,hK,hW] using hLen
  step with commitment_loop p.k p.w1_width w1 (back copied) stride 0#usize
    (by omega) (by simp) (by omega) hStride hR (by simpa only [hK,hW] using hFit)
    as ⟨filled,hFilled⟩
  step as ⟨bytes,hBytes⟩
  step as ⟨endPos,hEnd⟩
  step as ⟨input,hIn,hL⟩
  have hData : bvals input = abytes mu ++
      (takeMapped toPoly w1 ref.k).flatMap (Fips204.simpleBitPack ref.w1Width) := by
    unfold bvals
    rw [hIn,Array.val_to_slice]
    simp only [List.slice,List.drop_zero,Nat.sub_zero,List.map_take]
    change (abytes filled).take endPos.val = _
    have hE : endPos.val = 64+stride.val*p.k.val := by rw [hEnd,hBytes,Nat.mul_comm p.k.val]
    rw [hE,hFilled]
    simp [hCopyBytes,hK,hW]
  step as ⟨dst,put,_,hD,hPut⟩
  step with keccak.shake256_spec input dst as ⟨hashed,hHash,hContent⟩
  step
  step
  have hD' : dst.length = ref.cLen := by scalar_tac
  have hOut : (abytes (put hashed)).take ref.cLen = bvals hashed := by
    unfold abytes
    rw [hPut,setSlice_eq _ _ _ (by rw [Array.length_eq, ← Slice.length,hHash,hD']; scalar_tac)]
    simp only [List.take_zero,List.nil_append,List.map_append]
    exact List.take_left' (by simp [hHash,hD'])
  rw [hOut,hContent,hData,hD']
  rfl

end qum.mldsa
