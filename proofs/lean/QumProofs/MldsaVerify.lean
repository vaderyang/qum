import QumProofs.MldsaVerifyMath
import QumProofs.MldsaNorm
import QumProofs.MldsaPrehash
import QumProofs.MldsaHintCodec

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Canonical toPoly)
open qum.mldsa.sampling (takeMapped)

private def responsePoly (sig : List Nat) (width upper start i : Nat) : Fips204.Poly :=
  Fips204.bitUnpack width upper (Fips204.block sig (start + i*(32*width)) (32*width))

theorem signed_poly_canonical (width upper : Nat) (xs : List Nat) :
    ∀ x ∈ Fips204.bitUnpack width upper xs, x < Fips204.q := by
  unfold Fips204.bitUnpack
  intro x hx
  obtain ⟨y,_,rfl⟩ := _root_.Array.mem_map.1 hx
  apply Fips204.modQ_lt

private theorem response_loop (sig : Slice U8) (cols : Usize) (gamma : U32)
    (start width stride : Usize) (bound : U32) (z : PolyVector) (bad : U32) (row : Usize)
    (hl : cols.val ≤ 7) (hg : gamma.val ≤ 2^19) (hw : 1 ≤ width.val ∧ width.val ≤ 20)
    (hs : stride.val = 32*width.val) (hSize : start.val + cols.val*stride.val ≤ sig.length)
    (hb : bound.val ≤ Fips204.q) :
    verify_core_loop sig cols gamma start width stride bound z bad row ⦃ out flag =>
      (∀ i < cols.val, toPoly out.val[i]! = if i < row.val then toPoly z.val[i]! else
        responsePoly (bvals sig) width.val gamma.val start.val i) ∧
      (flag.val = 0 ↔ bad.val = 0 ∧ ∀ i < cols.val, row.val ≤ i →
        (responsePoly (bvals sig) width.val gamma.val start.val i).all (inBound bound.val)) ⦄ := by
  unfold verify_core_loop
  split
  · rename_i hit
    have hi : row.val < cols.val := hit
    have hRoom := Nat.mul_le_mul_right stride.val (show row.val+1 ≤ cols.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at hRoom
    step as ⟨off,hOff⟩
    step as ⟨pos,hPos⟩
    step as ⟨endPos,hEnd⟩
    step as ⟨src,hSrc,hLen⟩
    have hLen' : src.length = 32*width.val := by rw [hLen,hEnd,← hs]; omega
    have hBytes : bvals src = Fips204.block (bvals sig) (start.val + row.val*(32*width.val)) (32*width.val) := by
      simp only [bvals,hSrc,List.slice,List.map_take,List.map_drop,Fips204.block]
      rw [hEnd,show pos.val+stride.val-pos.val = stride.val by omega,hPos,hOff,hs]
    step as ⟨upper,hUpper⟩
    have hu : upper.val = gamma.val := by
      rw [hUpper,UScalar.hcast_val_eq,Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
    step as ⟨init,put,hInit,hPut⟩
    step with codec.bit_unpack_spec src width upper init hw (by rw [hu]; omega) hLen'
      as ⟨decoded,hDecoded⟩
    have hDecoded' : toPoly decoded = responsePoly (bvals sig) width.val gamma.val start.val row.val := by
      rw [hDecoded,hBytes,hu]
      simp [responsePoly]
    have hCan : Canonical decoded := canonical_of_poly _ (hDecoded ▸ signed_poly_canonical _ _ _)
    step as ⟨val,hVal⟩
    have hSame : val = decoded := by
      have hi8 : row.val < 8 := by omega
      rw [vector_value _ _ hi8 val hVal,hPut,sampling.get_set z row decoded _ (by scalar_tac),ite_eq_left rfl]
    step with norm_bad_spec val bound (hSame.symm ▸ hCan) hb as ⟨ok1,hNorm⟩
    step as ⟨bad1,hBad1,_⟩
    step as ⟨next,hNext⟩
    have hDec := usize_successor_decreases _ _ hNext
    step with response_loop sig cols gamma start width stride bound (put decoded) bad1 next hl hg hw hs hSize hb
      as ⟨out,flag,hOut,hFlag⟩
    refine ⟨?_,?_⟩
    · intro j hj
      have hj8 : j < 8 := by omega
      rw [hOut j hj,hNext,hPut,sampling.get_set z row decoded j hj8]
      by_cases he : j = row.val
      · subst j; simp [hDecoded']
      · simp [Ne.symm he,show j < row.val+1 ↔ j < row.val by omega]
    · have hOk : ok1.val = 0 ↔ (responsePoly (bvals sig) width.val gamma.val start.val row.val).all
          (inBound bound.val) := by
        rw [hNorm,hSame,hDecoded']
        cases (responsePoly (bvals sig) width.val gamma.val start.val row.val).all (inBound bound.val) <;> decide
      rw [hFlag,hBad1,UScalar.val_or,Nat.or_eq_zero_iff,hOk,hNext]
      constructor
      · rintro ⟨⟨hbad,hRow⟩,hRest⟩
        refine ⟨hbad,fun i hi' hrow => ?_⟩
        by_cases h : i = row.val
        · simpa [h] using hRow
        · exact hRest i hi' (by omega)
      · rintro ⟨hbad,hAll⟩
        exact ⟨⟨hbad,hAll _ hi (by rfl)⟩,fun i hi' hn => hAll i hi' (by omega)⟩
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨fun i hi => by simp [show i < row.val by scalar_tac],?_⟩
    exact ⟨fun h => ⟨h, fun _ _ _ => by exfalso; scalar_tac⟩,And.left⟩
termination_by Usize.max - row.val
decreasing_by (simp_wf; assumption)

private theorem responses_spec (p : Fips204.Params) (sig : List Nat)
    (out : PolyVector) (hl : p.l ≤ 7)
    (h : ∀ i < p.l, toPoly out.val[i]! = responsePoly sig p.zWidth p.gamma1 p.cLen i) :
    (takeMapped toPoly out p.l).toArray =
      (List.range p.l).toArray.map (responsePoly sig p.zWidth p.gamma1 p.cLen) := by
  rw [List.range_eq_range']
  apply vector_from_range _ _ 0 _ (by omega)
  intro j hj
  simpa using h _ hj

private theorem all_responses (p : Fips204.Params) (sig : List Nat) (bound : Nat) :
    Fips204.within bound ((List.range p.l).toArray.map (responsePoly sig p.zWidth p.gamma1 p.cLen)) = true ↔
      ∀ i < p.l, (responsePoly sig p.zWidth p.gamma1 p.cLen i).all (inBound bound) := by
  unfold Fips204.within
  rw [← _root_.Array.all_toList,_root_.Array.toList_map,List.toList_toArray,List.all_map,List.all_eq_true]
  simp only [List.mem_range,inBound,Function.comp_apply]
  rfl

private theorem verify_reference (set : Fips204.ParameterSet) (pk message sig : List Nat) :
    Fips204.verifyInternal set pk message sig =
      if pk.length = set.params.pkLen ∧ sig.length = set.params.sigLen then
        match Fips204.sigDecode set.params sig with
        | none => false
        | some (commitment,z,h) =>
          if Fips204.within (set.params.gamma1-set.params.beta) z then
            checkCommitment set.params pk commitment (Fips202.shake256 (Fips202.shake256 pk 64 ++ message) 64) z h
          else false
      else false := by
  unfold Fips204.verifyInternal
  by_cases hpk : pk.length = set.params.pkLen <;> by_cases hs : sig.length = set.params.sigLen <;> simp [hpk,hs]
  cases Fips204.sigDecode set.params sig with
  | none => rfl
  | some decoded =>
    obtain ⟨commitment,z,h⟩ := decoded
    cases hw : Fips204.within (set.params.gamma1-set.params.beta) z with
    | false => simp [hw]
    | true =>
      simp [hw,checkCommitment,recover]
      cases Fips204.expandA set.params (Fips204.pkDecode set.params pk).1 <;> rfl

private theorem wipe_hints_loop_result (h : Array (Array U8 256#usize) 8#usize) (i : Usize) :
    wipe_hints_loop h i ⦃ _ => True ⦄ := by
  unfold wipe_hints_loop
  split
  · rename_i ht
    simp only [MAX_K] at ht
    step*
  · simp
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

@[step] theorem wipe_hints_result (h : Array (Array U8 256#usize) 8#usize) : wipe_hints h ⦃ _ => True ⦄ :=
  wipe_hints_loop_result h 0#usize

private theorem zero_hint (i : Nat) (hi : i < 8) :
    codec.hintPoly (Array.repeat 8#usize (Array.repeat 256#usize 0#u8)).val[i]! = Fips204.zeroPoly := by
  rw [Array.repeat_val, getElem!_pos _ i (by simpa using hi),List.getElem_replicate]
  unfold codec.hintPoly Fips204.zeroPoly
  rw [abytes_repeat]
  rfl

private theorem verify_core_framed (set : ParameterSet) (pk message ctx sig : Slice U8)
    (framed : Bool) (hc : ctx.length < 256) (hPk : pk.length = set.toFips204.params.pkLen)
    (hSig : sig.length = set.toFips204.params.sigLen) :
    verify_core set pk message framed ctx sig ⦃ valid =>
      valid = Fips204.verifyInternal set.toFips204 (bvals pk)
        ((if framed then [0,ctx.length] else []) ++ bvals ctx ++ bvals message) (bvals sig) ⦄ := by
  let ref := set.toFips204.params
  have hk : ref.k ≤ 8 := by cases set <;> decide
  have hl : ref.l ≤ 7 := by cases set <;> decide
  have hg : ref.gamma1 ≤ 2^19 := by cases set <;> decide
  have hw : 1 ≤ ref.zWidth ∧ ref.zWidth ≤ 20 := by cases set <;> decide
  have hB : ref.beta ≤ ref.gamma1 := by cases set <;> decide
  have hTau : ref.tau ≤ 64 := by cases set <;> decide
  have hEta : ref.eta ≤ 4 := by cases set <;> decide
  have hBound : ref.gamma1-ref.beta ≤ Fips204.q := by cases set <;> decide
  rw [verify_reference,ite_eq_left (by simpa [bvals_length] using And.intro hPk hSig)]
  unfold verify_core
  dsimp only
  step as ⟨pkLen,hPL⟩
  simp [show pk.len = pkLen by scalar_tac]
  step as ⟨sigLen,hSL⟩
  rw [ite_eq_left (show sig.val.length = sigLen.val from hSig.trans hSL.symm)]
  step as ⟨p,hp⟩
  have hK : p.k.val = ref.k := hp.1
  have hL : p.l.val = ref.l := hp.2.1
  have hE : p.eta.val = ref.eta := hp.2.2.1
  have ht : p.tau.val = ref.tau := hp.2.2.2.1
  have hGamma : p.gamma1.val = ref.gamma1 := hp.2.2.2.2.1
  have hOmega : p.omega.val = ref.omega := hp.2.2.2.2.2.2.1
  have hC : p.commitment_len.val = ref.cLen := hp.2.2.2.2.2.2.2.1
  have hW : p.z_width.val = ref.zWidth := hp.2.2.2.2.2.2.2.2.2.1
  step as ⟨stride,hStride⟩
  have hStride' : stride.val = 32*ref.zWidth := by rw [hStride,hW]
  have hSigEq : sig.length = ref.cLen + ref.l*stride.val + ref.omega + ref.k := by
    rw [hSig,hStride',Fips204.Params.sigLen]
    change ref.cLen + ref.l*32*ref.zWidth + ref.omega + ref.k = _
    ring
  step as ⟨width,hWidths⟩
  step as ⟨endPos,hEndPos⟩
  have hEnd : endPos.val = ref.cLen+ref.l*stride.val := by rw [hEndPos,hWidths,hC,hL]
  step as ⟨hintBytes,hHint,hHintLen⟩
  have hHintSize : hintBytes.length = ref.omega+ref.k := by rw [hHintLen,hEnd,hSigEq]; omega
  have hHintBytes : bvals hintBytes = (bvals sig).drop (ref.cLen + 32*ref.zWidth*ref.l) := by
    simp only [bvals,hHint,List.map_drop,hEnd,hStride',Nat.mul_comm]
  step with codec.hint_bit_unpack_spec p ref hp hintBytes _ hk hHintSize (fun i hi => zero_hint i (by omega))
    as ⟨ok1,h,hDecoded⟩
  let refHint := codec.hintsAt h ref.k
  cases ok1
  · have hNone : Fips204.hintBitUnpack ref ((bvals sig).drop (ref.cLen+32*ref.zWidth*ref.l)) = none := by
      simpa [hHintBytes] using hDecoded.symm
    simp only [Bool.false_eq_true,↓reduceIte]
    step
    simp [Fips204.sigDecode, hNone,ref]
  · have hSome : Fips204.hintBitUnpack ref ((bvals sig).drop (ref.cLen+32*ref.zWidth*ref.l)) = some refHint := by
      simpa [hHintBytes,refHint] using hDecoded.symm
    simp only [↓reduceIte]
    step as ⟨tau,hTauCast⟩
    have hTau' : tau.val = ref.tau := by rw [hTauCast,← ht]; scalar_tac
    step as ⟨beta,hBeta⟩
    have hBeta' : beta.val = ref.beta := by rw [hBeta,hE,hTau',Fips204.Params.beta,Nat.mul_comm]
    step as ⟨bound,hBound'⟩
    have hLimit : bound.val = ref.gamma1-ref.beta := by rw [hBound',hGamma,hBeta']
    step with response_loop sig p.l p.gamma1 p.commitment_len p.z_width stride bound _ 0#u32 0#usize
      (by omega) (by omega) (by omega) hStride (by rw [hC,hL,hSigEq]; omega) (by omega)
      as ⟨z,bad,hZ,hBad⟩
    let refZ := (takeMapped toPoly z ref.l).toArray
    have hPolys : ∀ j < ref.l, toPoly z.val[j]! = responsePoly (bvals sig) ref.zWidth ref.gamma1 ref.cLen j := by
      intro j hj
      simpa [hW,hGamma,hC] using hZ j (by omega)
    have hRefZ := responses_spec ref (bvals sig) z hl hPolys
    have hSigDecode : Fips204.sigDecode ref (bvals sig) = some ((bvals sig).take ref.cLen,refZ,refHint) := by
      unfold Fips204.sigDecode
      dsimp only
      rw [hSome]
      change some (_,_,_) = _
      rw [show refZ = _ by exact hRefZ]
      have hPoly : responsePoly (bvals sig) ref.zWidth ref.gamma1 ref.cLen =
          fun i => Fips204.bitUnpack ref.zWidth ref.gamma1
            (Fips204.block (bvals sig) (ref.cLen+32*ref.zWidth*i) (32*ref.zWidth)) := by
        funext i
        unfold responsePoly
        rw [Nat.mul_comm i (32*ref.zWidth)]
      rw [hPoly]
    have hWithin : bad = 0#u32 ↔ Fips204.within (ref.gamma1-ref.beta) refZ = true := by
      have he : bad = 0#u32 ↔ bad.val = 0 := by scalar_tac
      rw [he,hBad,show refZ = _ by exact hRefZ, all_responses]
      simp [hL,hW,hGamma,hC,hLimit]
    rw [show Fips204.sigDecode set.toFips204.params (bvals sig) =
      some ((bvals sig).take ref.cLen,refZ,refHint) from hSigDecode]
    by_cases hGood : bad = 0#u32
    · have hw' : Fips204.within (set.toFips204.params.gamma1-set.toFips204.params.beta) refZ = true :=
        hWithin.mp hGood
      simp only [hGood,hw',↓reduceIte,Bool.true_and]
      step as ⟨pair,hDst,hBack⟩
      obtain ⟨dst,back⟩ := pair
      dsimp only [Prod.fst,Prod.snd] at hDst hBack
      step with keccak.shake256_spec pk dst as ⟨hash,hHash,hData⟩
      have hd : dst.length = (64#usize).val := by rw [Slice.length,hDst,Array.length_eq]
      have hTr : abytes (back hash) = Fips202.shake256 (bvals pk) 64 := by
        rw [hBack,abytes_from_slice _ _ (hHash.trans hd),hData,hd]
        rfl
      step as ⟨tr,hTrSlice⟩
      step with message_hash_spec tr framed ctx message _ (by rw [hTrSlice]; simp) (by omega)
        as ⟨mu,hMu⟩
      have hDigest : abytes mu = Fips202.shake256 (Fips202.shake256 (bvals pk) 64 ++
          ((if framed then [0,ctx.length] else []) ++ bvals ctx ++ bvals message)) 64 := by
        simpa only [hTrSlice,bvals_to_slice,hTr,List.append_assoc] using hMu
      step as ⟨buf,_,_⟩
      obtain ⟨scratch,put⟩ := buf
      try dsimp only
      step
      step as ⟨commitment,hComm,hCL⟩
      have hComm' : bvals commitment = (bvals sig).take ref.cLen := by
        simp [bvals,hComm,List.slice,List.map_take,hC]
      have hCommitLen : commitment.length = ref.cLen := by
        have he := congrArg List.length hComm'
        simpa [bvals_length,Nat.min_eq_left (show ref.cLen ≤ sig.length by omega)] using he
      have hCan : ∀ i < ref.l, Canonical z.val[i]! := by
        intro i hi
        apply canonical_of_poly
        rw [hPolys i hi,responsePoly]
        exact signed_poly_canonical _ _ _
      step with verify_commitment_spec set.toFips204 p hp pk commitment mu z h hPk hCommitLen hCan
        as ⟨result,hValid⟩
      obtain ⟨valid,trash⟩ := result
      dsimp only [Prod.fst,Prod.snd] at hValid
      step as ⟨tail,_,_⟩
      obtain ⟨wipe,put⟩ := tail
      try dsimp only
      step*
      rw [hValid,hComm',hDigest]
      simp only [List.append_assoc]
      rfl
    · have hReject : Fips204.within (set.toFips204.params.gamma1-set.toFips204.params.beta) refZ = false :=
        Bool.eq_false_iff.mpr (fun he => hGood (hWithin.mpr he))
      simp only [hGood,hReject,↓reduceIte,Bool.false_and]
      step*

private theorem verify_core_raw (set : ParameterSet) (pk message ctx sig : Slice U8)
    (hCtx : bvals ctx = []) (hPk : pk.length = set.toFips204.params.pkLen)
    (hSig : sig.length = set.toFips204.params.sigLen) :
    verify_core set pk message false ctx sig ⦃ valid =>
      valid = Fips204.verifyInternal set.toFips204 (bvals pk) (bvals message) (bvals sig) ⦄ := by
  have hc : ctx.length = 0 := by rw [←bvals_length,hCtx]; rfl
  simpa [hCtx] using verify_core_framed set pk message ctx sig false (by omega) hPk hSig

/-- Verification has the FIPS 204 result on arbitrary public keys, signatures,
    and already framed messages, including malformed inputs. -/
theorem verify_internal_spec (set : ParameterSet) (pk message sig : Slice U8) :
    verify_internal set pk message sig ⦃ valid =>
      valid = Fips204.verifyInternal set.toFips204 (bvals pk) (bvals message) (bvals sig) ⦄ := by
  by_cases h : pk.length = set.toFips204.params.pkLen ∧ sig.length = set.toFips204.params.sigLen
  · unfold verify_internal
    step as ⟨ctx,hCtx⟩
    have he : bvals ctx = [] := by rw [hCtx,bvals_to_slice]; rfl
    exact verify_core_raw set pk message ctx sig he h.1 h.2
  · have he : pk.length ≠ set.toFips204.params.pkLen ∨ sig.length ≠ set.toFips204.params.sigLen := by
      tauto
    rw [verify_reference,ite_eq_right (by simpa [bvals_length] using h)]
    exact verify_internal_invalid_length set pk message sig he


/-- Pure FIPS 204 verification, including the public context framing used by
    signed v3 files and the rejection of oversized contexts. -/
theorem verify_pure_spec (set : ParameterSet) (pk message ctx sig : Slice U8) :
    verify set pk message ctx sig ⦃ valid =>
      valid = Fips204.verify set.toFips204 (bvals pk) (bvals message) (bvals ctx) (bvals sig) ⦄ := by
  unfold verify Fips204.verify
  dsimp only
  split
  · have hc : ctx.length ≤ 255 := by scalar_tac
    simp only [bvals_length,decide_eq_true hc,Bool.true_and,Fips204.pureMessage]
    by_cases hs : pk.length = set.toFips204.params.pkLen ∧ sig.length = set.toFips204.params.sigLen
    · simpa [bvals_length] using verify_core_framed set pk message ctx sig true (by omega) hs.1 hs.2
    · rw [verify_reference,ite_eq_right (by simpa only [bvals_length] using hs)]
      unfold verify_core
      step as ⟨pkLen,hpk⟩
      split
      · simp
      · step as ⟨sigLen,hsig⟩
        split
        · simp
        · exfalso; apply hs; constructor <;> scalar_tac
  · have hc : ¬ctx.length ≤ 255 := by scalar_tac
    simp [bvals_length,hc]

end qum.mldsa
