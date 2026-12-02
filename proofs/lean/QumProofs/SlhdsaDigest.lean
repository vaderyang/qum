import QumProofs.SlhdsaBytes

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length)

namespace qum.slhdsa

private theorem to_int_loop_spec (bytes : Slice U8) (acc : U64) (i : Usize)
    (hl : bytes.length ≤ 8) (hi : i.val ≤ bytes.length) (ha : acc.val < 256 ^ i.val) :
    to_int_loop bytes acc i ⦃ out =>
      out.val = ((bvals bytes).drop i.val).foldl (fun x b => 256*x+b) acc.val ∧
        out.val < 256 ^ bytes.length ⦄ := by
  unfold to_int_loop
  dsimp only
  split
  · have hi' : i.val < bytes.length := by scalar_tac
    have hStep : 256 ^ (i.val+1) ≤ 2^64 := by
      change (2^8 : Nat) ^ (i.val+1) ≤ 2^64
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hMult : acc.val * 256 + 255 < 256^(i.val+1) := by rw [pow_succ]; omega
    step as ⟨shifted, hShifted, _⟩
    step as ⟨byte, hByte⟩
    step as ⟨wide, hWide⟩
    step as ⟨combined, hCombined, _⟩
    step as ⟨i', hI'⟩
    have hShift : shifted.val = acc.val <<< 8 := by
      rw [hShifted]
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftLeft_eq, U64.size, U64.numBits]
      change acc.val * 256 < 2^64
      exact (lt_of_le_of_lt (Nat.le_add_right _ _) hMult).trans_le hStep
    have hByteBound : byte.val < 2^8 := byte.bv.isLt
    have hc : combined.val = 256 * acc.val + byte.val := by
      rw [hCombined, UScalar.val_or, hShift,hWide,U8.cast_U64_val_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) hByteBound, Nat.shiftLeft_eq]
      omega
    have hBound : combined.val < 256^i'.val := by rw [hI',hc]; omega
    have hdec : bytes.length-i'.val < bytes.length-i.val := by omega
    step with to_int_loop_spec bytes combined i' hl (by omega) hBound as ⟨out,hOut,hOutBound⟩
    refine ⟨?_, hOutBound⟩
    have hb : i.val < (bvals bytes).length := by rw [bvals_length]; exact hi'
    have hv : (bvals bytes)[i.val] = byte.val := by
      rw [hByte]
      simp [bvals]
    rw [hOut,hI',hc,List.drop_eq_getElem_cons hb,hv,List.foldl_cons]
  · have he : i.val = bytes.length := by scalar_tac
    simp [WP.spec_ok, he, bvals_length, he ▸ ha]
termination_by bytes.length - i.val
decreasing_by assumption

/-- The extracted big-endian reader implements Algorithm 2 at widths up to
    the full 64-bit tree index. -/
@[step] theorem to_int_spec (bytes : Slice U8) (hl : bytes.length ≤ 8) :
    to_int bytes ⦃ out => out.val = Fips205.toInt (bvals bytes) ∧
      out.val < 256^bytes.length ⦄ := by
  unfold to_int
  simpa [Fips205.toInt] using to_int_loop_spec bytes 0#u64 0#usize hl (by simp) (by decide)

private theorem high_mask (b : Nat) (hb : b ≤ 64) :
    ((2^64-1 : Nat) >>> (64-b)) = 2^b-1 := by
  have eq : (2^64 : Nat) = 2^b * 2^(64-b) := by rw [← pow_add, show b+(64-b) = 64 by omega]
  have h₁ := Nat.two_pow_pos b
  have h₂ := Nat.two_pow_pos (64-b)
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul,Nat.one_mul,eq]
    omega
  · rw [Nat.sub_add_cancel (show 1 ≤ 2^b by omega), ← eq]
    omega

private theorem digest_widths (set : Fips205.ParameterSet) :
    let p := set.params
    p.k*p.a ≤ 490 ∧ 0 < p.treeBits ∧ p.treeBits ≤ 64 ∧ p.treeLen ≤ 8 ∧
      p.leafLen ≤ 2 ∧ p.digestLen ≤ 64 := by
  cases set <;> decide

/-- Algorithm 19 and 20's digest partition, including the 64-bit tree
    address in SHAKE-256f and the independent rounding of the three fields. -/
@[step] theorem digest_indices_spec (p : Params) (set : Fips205.ParameterSet)
    (digest : Array U8 64#usize) (hp : p.Matches set.params) :
    digest_indices p digest ⦃ mdLen tree leaf =>
      mdLen.val = set.params.mdLen ∧
      tree.val = (Fips205.digestIndices set.params (abytes digest)).2.1 ∧
      leaf.val = (Fips205.digestIndices set.params (abytes digest)).2.2 ⦄ := by
  unfold digest_indices
  obtain ⟨hn,hd,hh,ha,hk⟩ := hp
  obtain ⟨hka,hTreeMin,hTreeMax,hTreeLen,hLeafLen,hTotal⟩ := digest_widths set
  have hB := parameters_bounds set
  have hd₀ : 0 < p.d.val := by rw [hd]; exact hB.2.1.1
  have hh₉ : p.h_prime.val ≤ 9 := by rw [hh]; exact hB.2.2.1
  have hProd : p.k.val*p.a.val ≤ 490 := by rwa [hk,ha]
  have hBitsProd : (p.d.val-1)*p.h_prime.val ≤ 64 := by
    rw [hd,hh]; exact hTreeMax
  step as ⟨a,hA⟩
  have ha' : a.val = p.a.val := by rw [hA,U32.cast_Usize_val_eq]
  step as ⟨bits,hBits⟩
  step as ⟨rounded,hRounded⟩
  step as ⟨md,hMd⟩
  have hmd : md.val = set.params.mdLen := by
    rw [hMd,hRounded,hBits,ha',hk,ha]
    rfl
  step as ⟨layers,hLayers,_⟩
  step as ⟨treeBits,hTreeBits⟩
  have hTree : treeBits.val = set.params.treeBits := by
    rw [hTreeBits,hLayers,hd,hh]
    rfl
  step as ⟨treeSize,hTreeSize⟩
  have hts : treeSize.val = set.params.treeBits := by rw [hTreeSize,U32.cast_Usize_val_eq,hTree]
  step as ⟨tRound,hTRound⟩
  step as ⟨tLen,hTLen⟩
  have htlen : tLen.val = set.params.treeLen := by rw [hTLen,hTRound,hts]; rfl
  step as ⟨tEnd,hTEnd⟩
  step as ⟨leafSize,hLeafSize⟩
  have hls : leafSize.val = set.params.hPrime := by rw [hLeafSize,U32.cast_Usize_val_eq,hh]
  step as ⟨lRound,hLRound⟩
  step as ⟨lLen,hLLen⟩
  have hllen : lLen.val = set.params.leafLen := by rw [hLLen,hLRound,hls]; rfl
  step as ⟨lEnd,hLEnd⟩
  have hEnd : lEnd.val = set.params.digestLen := by rw [hLEnd,hTEnd,hmd,htlen,hllen]; rfl
  step as ⟨t,tBytes,tLen⟩
  have htb : t.length ≤ 8 := by rw [tLen,hTEnd,Nat.add_sub_cancel_left,htlen]; exact hTreeLen
  step as ⟨rawTree,hRawTree,_⟩
  step as ⟨shift,hShift,_⟩
  step as ⟨mask,hMask,_⟩
  step as ⟨tree,hTreeOut,_⟩
  step as ⟨l,lBytes,lLen'⟩
  have hlb : l.length ≤ 2 := by rw [lLen',hLEnd,Nat.add_sub_cancel_left,hllen]; exact hLeafLen
  step with to_int_spec l (by omega) as ⟨rawLeaf,hRawLeaf,hRawBound⟩
  step as ⟨castLeaf,hCastLeaf⟩
  step as ⟨power,hPower,_⟩
  have hPow : power.val = 2^p.h_prime.val := by
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hh₉
    rw [hPower,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt
      (by rw [U32.size,U32.numBits]; change 2^p.h_prime.val < 4294967296; omega)]
  have hPow' := Nat.two_pow_pos p.h_prime.val
  step as ⟨leafMask,hLeafMask,_⟩
  step as ⟨leaf,hLeafOut,_⟩
  refine ⟨hmd, ?_, ?_⟩
  · have hmask : mask.val = 2^set.params.treeBits-1 := by
      rw [hMask,hShift,hTree]
      exact high_mask _ hTreeMax
    rw [hTreeOut,UScalar.val_and,hmask,Nat.and_two_pow_sub_one_eq_mod,hRawTree,
      array_slice_bytes digest t _ _ (by simpa using tBytes),hTEnd,Nat.add_sub_cancel_left,hmd,htlen]
    rfl
  · have hlcast : castLeaf.val = rawLeaf.val := by
      rw [hCastLeaf,UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      change rawLeaf.val < 2^32
      exact hRawBound.trans_le (Nat.pow_le_pow_right (by decide) hlb |>.trans (by decide : 256^2 ≤ 2^32))
    rw [hLeafOut,UScalar.val_and,hLeafMask,hPow,Nat.and_two_pow_sub_one_eq_mod,hlcast,hRawLeaf,
      array_slice_bytes digest l _ _ (by simpa using lBytes),hLEnd,Nat.add_sub_cancel_left,
      hTEnd,hmd,htlen,hllen,hh]
    rfl

private theorem message_prefix (first rest : Slice U8) (s copied t done : Slice U8)
    (put₁ put₂ : Slice U8 → Array U8 98#usize)
    (hb : first.length+rest.length ≤ 98)
    (hs : s.val = (Array.repeat 98#usize 0#u8).val)
    (hc : copied.val = s.val.setSlice! 0 first.val)
    (hp₁ : put₁ = (Array.repeat 98#usize 0#u8).from_slice)
    (ht : t.val = (put₁ copied).val)
    (hd : done.val = t.val.setSlice! first.length rest.val)
    (hp₂ : put₂ = (put₁ copied).from_slice) :
    (abytes (put₂ done)).take (first.length+rest.length) = bvals first ++ bvals rest := by
  have h₁ := copy_into _ _ _ _ 0 hs hc
  have h₂ := copy_into _ _ _ _ first.length ht hd
  have hFit₂ : first.length+(bvals rest).length ≤ (abytes (put₁ copied)).length := by
    rw [bvals_length,abytes_length]; exact hb
  have hFit₁ : 0+(bvals first).length ≤ (abytes (Array.repeat 98#usize 0#u8)).length := by
    rw [bvals_length,abytes_length,Nat.zero_add]
    change first.length ≤ 98
    omega
  have e₁ := take_after_copy _ _ _ hFit₁
  simp only [Nat.zero_add,List.take_zero,List.nil_append,bvals_length] at e₁
  rw [hp₂,abytes_from_slice _ _ h₂.2,h₂.1,← bvals_length rest,take_after_copy _ _ _ hFit₂,
    hp₁,abytes_from_slice _ _ h₁.2,h₁.1,e₁]

/-- The byte input to SHAKE256 in the internal PRF_msg and H_msg calls. -/
@[step] theorem hash_message_internal_spec (first rest message : Slice U8) (out : Array U8 64#usize)
    (hb : first.length+rest.length ≤ 96) :
    hash_message first rest none message out ⦃ s =>
      abytes s = Fips202.shake256 (bvals first ++ bvals rest ++ bvals message) 64 ⦄ := by
  unfold hash_message
  step as ⟨s,put₁,hs,hp₁⟩
  step as ⟨copied,hc⟩
  step as ⟨t,put₂,ht,hp₂⟩
  step as ⟨done,hd⟩
  step as ⟨pos,hPos⟩
  have h : (abytes (put₂ done)).take pos.val = bvals first ++ bvals rest := by
    rw [hPos]
    exact message_prefix first rest s copied t done put₁ put₂ (by omega) hs hc hp₁ ht hd hp₂
  step as ⟨front,hFront,_⟩
  step as ⟨empty,hEmpty⟩
  step with keccak.shake256_parts_spec as ⟨result,hResult⟩
  step
  step
  have hNil : bvals (Std.Array.empty U8).to_slice = [] := rfl
  rw [hResult,array_prefix_bytes (put₂ done) front _ (by simpa using hFront),h,hEmpty]
  simp [hNil]

end qum.slhdsa
