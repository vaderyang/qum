import QumProofs.SlhdsaDigest
import QumProofs.SlhdsaFors
import QumProofs.SlhdsaHypertree
import QumProofs.SlhdsaKeygen

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length)

namespace Fips205

private theorem chunk_take (xs : Bytes) (start count n : Nat) (h : start+count ≤ n) :
    chunk (xs.take n) start count = chunk xs start count := by
  rw [chunk,List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  rfl

theorem digestIndices_take (p : Params) (xs : Bytes) :
    digestIndices p (xs.take p.digestLen) = digestIndices p xs := by
  unfold digestIndices
  rw [List.take_take,Nat.min_eq_left (by unfold Params.digestLen; omega),
    chunk_take _ _ _ _ (by unfold Params.digestLen; omega),
    chunk_take _ _ _ _ (by unfold Params.digestLen; omega)]

theorem digestIndices_hash64 (p : Params) (input : Bytes) (h : p.digestLen ≤ 64) :
    digestIndices p (Fips202.shake256 input 64) = digestIndices p (Fips202.shake256 input p.digestLen) := by
  rw [← shake256_take input p.digestLen 64 h (by decide), digestIndices_take]

end Fips205

namespace qum.slhdsa

private theorem params_eq (p : Params) (set : Fips205.ParameterSet) (h : p.Matches set.params) :
    p.spec = set.params := by
  obtain ⟨hn,hd,hh,ha,hk⟩ := h
  unfold Params.spec
  rw [hn,hd,hh,ha,hk]

@[step] theorem fors_sig_len_spec (p : Params) (hn : p.n.val ≤ 32) (ha : p.a.val ≤ 14)
    (hk : p.k.val ≤ 35) :
    p.fors_sig_len ⦃ out => out.val = p.spec.forsLen ⦄ := by
  unfold Params.fors_sig_len
  have hnk := Nat.mul_le_mul hn hk
  step as ⟨nk,hNk⟩
  step as ⟨a,hA⟩
  have hc : a.val = p.a.val := by rw [hA,U32.cast_Usize_val_eq]
  step as ⟨count,hCount⟩
  have hmax : nk.val*count.val ≤ 16800 := Nat.mul_le_mul (by omega : nk.val ≤ 1120)
    (by scalar_tac : count.val ≤ 15)
  step as ⟨out,hOut⟩
  rw [hOut,hNk,hCount,hc]
  change p.n.val*p.k.val*(1+p.a.val) = p.k.val*(1+p.a.val)*p.n.val
  ac_rfl

@[step] theorem signature_len_spec (p : Params) (hn : p.n.val ≤ 32) (hh : p.h_prime.val ≤ 9)
    (ha : p.a.val ≤ 14) (hk : p.k.val ≤ 35) (hd : p.d.val ≤ 22) :
    p.signature_len ⦃ out => out.val = p.spec.sigLen ⦄ := by
  unfold Params.signature_len
  step as ⟨fors,hFors⟩
  have hF : p.spec.forsLen ≤ 16800 := Nat.mul_le_mul
    (Nat.mul_le_mul hk (show 1+p.a.val ≤ 15 by omega)) hn
  step as ⟨prefixLen,hPrefixLen⟩
  step as ⟨d,hD⟩
  have hD' : d.val = p.d.val := by rw [hD,U32.cast_Usize_val_eq]
  step as ⟨xmss,hXmss⟩
  have hX : p.spec.xmssLen ≤ 2432 := Nat.mul_le_mul (show 2*p.n.val+3+p.h_prime.val ≤ 76 by omega) hn
  have hHt : d.val*xmss.val ≤ 53504 := Nat.mul_le_mul (by omega : d.val ≤ 22)
    (show xmss.val ≤ 2432 by rwa [hXmss])
  step as ⟨ht,hHtLen⟩
  step as ⟨out,hOut⟩
  rw [hOut,hPrefixLen,hFors,hHtLen,hD',hXmss]
  rfl

private theorem prefix_slice (s t : Slice U8) (n : Nat) (h : t.val = s.val.slice 0 n) :
    bvals t = (bvals s).take n := by
  simpa [Fips205.chunk] using slice_bytes s t 0 n h

private theorem suffix_slice (s t : Slice U8) (n : Nat) (h : t.val = s.val.drop n) :
    bvals t = (bvals s).drop n := by simp [bvals,h]

/-- Algorithm 20, with rejection on malformed public key and signature lengths. -/
theorem slh_verify_internal_spec (set : ParameterSet) (pk message signature : Slice U8) :
    slh_verify_internal set pk message signature ⦃ verdict =>
      verdict = Fips205.verifyInternal set.toFips205 (bvals pk) (bvals message) (bvals signature) ⦄ := by
  unfold slh_verify_internal verify_inner
  dsimp only
  step as ⟨p,hp⟩
  let q := set.toFips205.params
  have hQ : p.spec = q := params_eq p set.toFips205 hp
  obtain ⟨hn,hd,hh,ha,hk⟩ := hp
  obtain ⟨⟨hN0,hN⟩,⟨hD0,hD⟩,hH,hA,hK,_hT,hTotal⟩ := parameters_bounds set.toFips205
  have n0 : 0 < p.n.val := by omega
  have n32 : p.n.val ≤ 32 := by omega
  have d22 : p.d.val ≤ 22 := by omega
  have h9 : p.h_prime.val ≤ 9 := by omega
  have a14 : p.a.val ≤ 14 := by omega
  have k35 : p.k.val ≤ 35 := by omega
  step as ⟨pkLen,hPkLen⟩
  have hPkL : pkLen.val = 2*q.n := by rw [hPkLen,hn]
  split
  · have hNe : pk.length ≠ 2*q.n := by scalar_tac
    simp [WP.spec_ok,Fips205.verifyInternal,bvals_length,hNe,q]
  · have hPK : pk.length = 2*q.n := by scalar_tac
    step as ⟨sigLen,hSigLen⟩
    have hSigL : sigLen.val = q.sigLen := hSigLen.trans (congrArg Fips205.Params.sigLen hQ)
    split
    · have hNe : signature.length ≠ q.sigLen := by scalar_tac
      simp [WP.spec_ok,Fips205.verifyInternal,bvals_length,hPK,hNe,q]
    · have hSig : signature.length = q.sigLen := by scalar_tac
      have hSig' : signature.length = p.n.val + q.forsLen + q.d*q.xmssLen := by
        rw [hSig,hn]; rfl
      step as ⟨pkSeed,hSeed,hSeedLen⟩
      step as ⟨r,hR,hRLen⟩
      step as ⟨digest,hDigest⟩
      step with digest_indices_spec p set.toFips205 digest ⟨hn,hd,hh,ha,hk⟩
        as ⟨mdLen,treeIdx,leaf,hMd,hTree,hLeaf⟩
      have hBytesR : bvals r = (bvals signature).take q.n := by
        rw [prefix_slice signature r _ hR,hn]
      have hHash : Fips205.digestIndices q (abytes digest) =
          Fips205.digestIndices q (Fips202.shake256
            ((bvals signature).take q.n ++ bvals pk ++ bvals message) q.digestLen) := by
        rw [hDigest,hBytesR,Fips205.digestIndices_hash64 _ _ hTotal]
      have hMdWidth : q.mdLen ≤ 64 := by
        change q.mdLen + q.treeLen + q.leafLen ≤ 64 at hTotal
        omega
      step as ⟨forsLen,hForsLen⟩
      have hForsL : forsLen.val = q.forsLen := hForsLen.trans (congrArg Fips205.Params.forsLen hQ)
      have hFit : p.n.val + forsLen.val ≤ signature.length := by omega
      step as ⟨endFors,hEndFors⟩
      step as ⟨md,hMD,hMDLen⟩
      step as ⟨forsSig,hForsSig,hForsSigLen⟩
      have hMdBits : p.k.val*p.a.val ≤ 8*md.length := by
        rw [hk,ha,hMDLen,hMd]
        change q.k*q.a ≤ 8*((q.k*q.a+7)/8)
        omega
      have hForSigLen : forsSig.length = p.k.val*((1+p.a.val)*p.n.val) := by
        rw [hForsSigLen,hEndFors,Nat.add_sub_cancel_left,hForsLen,Fips205.Params.forsLen,Params.spec]
        ac_rfl
      step as ⟨root,hRoot⟩
      step as ⟨rootBytes,hRootBytes,hRootLen⟩
      step as ⟨htSig,hHtSig,hHtSigLen⟩
      step as ⟨expected,hExpected,hExpectedLen⟩
      have hHtSig' : htSig.length = p.d.val*p.spec.xmssLen := by
        rw [hHtSigLen,hSig',hEndFors,hForsL,hd,hQ,Nat.add_sub_cancel_left]
      step as ⟨out,hOut⟩
      have hSeedB : bvals pkSeed = (bvals pk).take q.n := by rw [prefix_slice pk pkSeed _ hSeed,hn]
      have hMdB : bvals md = (Fips205.digestIndices q (abytes digest)).1 := by
        rw [array_prefix_bytes digest md _ (by simpa using hMD),hMd]; rfl
      have hForsB : bvals forsSig = Fips205.chunk (bvals signature) q.n q.forsLen := by
        rw [slice_bytes signature forsSig _ _ hForsSig,hEndFors,Nat.add_sub_cancel_left,hn,hForsL]
      have hHtB : bvals htSig = (bvals signature).drop (q.n+q.forsLen) := by
        rw [suffix_slice signature htSig _ hHtSig,hEndFors,hn,hForsL]
      have hEB : bvals expected = (bvals pk).drop q.n := by rw [suffix_slice pk expected _ hExpected,hn]
      have hRB : bvals rootBytes = tree.nodeBytes p.n.val root :=
        array_prefix_bytes root rootBytes _ (by simpa using hRootBytes)
      change tree.nodeBytes p.n.val root =
        Fips205.forsPkFromSig p.spec (bvals pkSeed) ⟨0, treeIdx.val⟩ leaf.val
          (bvals md) (bvals forsSig) at hRoot
      rw [hOut,hRB,hRoot,hSeedB,hMdB,hForsB,hHtB,hEB,hTree,hLeaf,hHash,hQ]
      change _ = Fips205.verifyInternal set.toFips205 (bvals pk) (bvals message) (bvals signature)
      simp [Fips205.verifyInternal,bvals_length,hPK,hSig,q]

private theorem check_sign_internal_spec (set : ParameterSet) (sk sig : Slice U8)
    (addRand : Option (Slice U8)) :
    check_sign_inputs set sk none addRand sig ⦃ out =>
      out = if sk.length = 4 * set.toFips205.params.n ∧ sig.length = set.toFips205.params.sigLen ∧
          (∀ r, addRand = some r → r.length = set.toFips205.params.n) then .Ok ()
        else .Err .InvalidLength ⦄ := by
  obtain ⟨⟨_, hN⟩, ⟨_, hD⟩, hH, hA, hK, _, _⟩ := parameters_bounds set.toFips205
  unfold check_sign_inputs ParameterSet.secret_key_len ParameterSet.signature_len ParameterSet.randomness_len
  dsimp only
  step as ⟨p,hp⟩
  have he := hp.1
  have hn : p.n.val ≤ 32 := he ▸ hN
  step as ⟨skLen,hSkLen⟩
  split
  · have hSk : sk.length ≠ 4 * set.toFips205.params.n := by scalar_tac
    simp [WP.spec_ok,hSk]
  · have hSk : sk.length = 4 * set.toFips205.params.n := by scalar_tac
    step as ⟨p',hp'⟩
    have hq := params_eq p' set.toFips205 hp'
    obtain ⟨hn',hd',hh',ha',hk'⟩ := hp'
    have hn₁ : p'.n.val ≤ 32 := hn' ▸ hN
    have hd₁ : p'.d.val ≤ 22 := hd' ▸ hD
    have hh₁ : p'.h_prime.val ≤ 9 := hh' ▸ hH
    have ha₁ : p'.a.val ≤ 14 := ha' ▸ hA
    have hk₁ : p'.k.val ≤ 35 := hk' ▸ hK
    step as ⟨sigLen,hSigLen⟩
    have hSigL : sigLen.val = set.toFips205.params.sigLen := by rw [hSigLen,hq]
    split
    · have hSig : sig.length ≠ set.toFips205.params.sigLen := by scalar_tac
      simp [WP.spec_ok,hSk,hSig]
    · have hSig : sig.length = set.toFips205.params.sigLen := by scalar_tac
      cases addRand with
      | none => simp [WP.spec_ok,hSk,hSig]
      | some r =>
        dsimp only
        step as ⟨p'',hp''⟩
        have he := hp''.1
        split
        · have hRand : r.length ≠ set.toFips205.params.n := by scalar_tac
          simp [WP.spec_ok,hSk,hSig,hRand]
        · have hRand : r.length = set.toFips205.params.n := by scalar_tac
          simp [WP.spec_ok,hSk,hSig,hRand]

/-- Incorrect lengths are rejected before the signature buffer is written. -/
theorem slh_sign_internal_invalid_length (set : ParameterSet) (sk message signature : Slice U8)
    (addRand : Option (Slice U8))
    (h : ¬ (sk.length = 4 * set.toFips205.params.n ∧ signature.length = set.toFips205.params.sigLen ∧
      (∀ r, addRand = some r → r.length = set.toFips205.params.n))) :
    slh_sign_internal set sk message addRand signature ⦃ status out =>
      status = .Err .InvalidLength ∧ out = signature ⦄ := by
  unfold slh_sign_internal sign_inner
  step with check_sign_internal_spec set sk signature addRand as ⟨status,hStatus⟩
  rw [ite_eq_right h] at hStatus
  simp [hStatus, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem randomizer_spec (skPrf pkSeed message : Slice U8) (addRand : Option (Slice U8))
    (out : Array U8 64#usize) (hPrf : skPrf.length ≤ 32) (hPk : pkSeed.length ≤ 32)
    (hRand : ∀ r, addRand = some r → r.length ≤ 32) :
    (match addRand with
      | none => hash_message skPrf pkSeed none message out
      | some r => hash_message skPrf r none message out) ⦃ s =>
      abytes s = Fips202.shake256 (bvals skPrf ++ (addRand.map bvals).getD (bvals pkSeed) ++ bvals message) 64 ⦄ := by
  cases addRand with
  | none => exact hash_message_internal_spec skPrf pkSeed message out (by omega)
  | some r =>
    have h := hRand r rfl
    exact hash_message_internal_spec skPrf r message out (by omega)

/-- Algorithm 19 for appropriately sized keys, output buffers and optional
    randomness. The theorem covers both choices of opt_rand. -/
theorem slh_sign_internal_spec (set : ParameterSet) (sk message signature : Slice U8)
    (addRand : Option (Slice U8)) (hSk : sk.length = 4*set.toFips205.params.n)
    (hSig : signature.length = set.toFips205.params.sigLen)
    (hRand : ∀ r, addRand = some r → r.length = set.toFips205.params.n) :
    slh_sign_internal set sk message addRand signature ⦃ status out =>
      status = .Ok () ∧ some (bvals out) =
        Fips205.signInternal set.toFips205 (bvals sk) (bvals message) (addRand.map bvals) ⦄ := by
  unfold slh_sign_internal sign_inner
  step with check_sign_internal_spec set sk signature addRand as ⟨status,hStatus⟩
  rw [hStatus,ite_eq_left ⟨hSk,hSig,hRand⟩]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  step as ⟨p,hp⟩
  let q := set.toFips205.params
  have hQ : p.spec = q := params_eq p set.toFips205 hp
  obtain ⟨hn,hd,hh,ha,hk⟩ := hp
  obtain ⟨⟨hN0,hN⟩,⟨hD0,hD⟩,hH,hA,hK,_hT,hTotal⟩ := parameters_bounds set.toFips205
  have n0 : 0 < p.n.val := by omega
  have n32 : p.n.val ≤ 32 := by omega
  have d22 : p.d.val ≤ 22 := by omega
  have h9 : p.h_prime.val ≤ 9 := by omega
  have a14 : p.a.val ≤ 14 := by omega
  have k35 : p.k.val ≤ 35 := by omega
  have hSig' : signature.length = p.n.val+q.forsLen+q.d*q.xmssLen := by rw [hSig,hn]; rfl
  step as ⟨skSeed,hSeed,hSeedLen⟩
  step as ⟨pkPos,hPkPos⟩
  step as ⟨skPrf,hPrf,hPrfLen⟩
  step as ⟨pk,hPk,hPkLen⟩
  step as ⟨pkSeed,hPkSeed,hPkSeedLen⟩
  case h =>
    change p.n.val ≤ pk.length
    rw [hPkLen,hPkPos,hSk,hn]
    omega
  have hPrfN : skPrf.length ≤ 32 := by rw [hPrfLen,hPkPos]; omega
  have hOptN : ∀ r, addRand = some r → r.length ≤ 32 := by
    intro r hh
    rw [hRand r hh]
    exact hN
  refine WP.spec_bind (randomizer_spec skPrf pkSeed message addRand
    (Array.repeat 64#usize 0#u8) hPrfN (by omega) hOptN) ?_
  intro randomizer hRandomizer
  step as ⟨randomizerBytes,hRandomizerBytes,hRandomLen⟩
  step as ⟨sigR,hSigR⟩
  step
  step
  have hSigRLen : sigR.length = signature.length := by simp [Slice.length,hSigR]
  step as ⟨r,hR,hRLen⟩
  step
  have hDigestInput : r.length + pk.length ≤ 96 := by
    rw [hRLen,hPkLen,hPkPos,hSk,hn]
    omega
  step as ⟨digest,hDigest⟩
  step with digest_indices_spec p set.toFips205 digest ⟨hn,hd,hh,ha,hk⟩
    as ⟨mdLen,treeIdx,leaf,hMd,hTree,hLeaf⟩
  have hLeafBound : leaf.val < 512 := by
    rw [hLeaf]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hH)
  have hMdWidth : q.mdLen ≤ 64 := by
    change q.mdLen+q.treeLen+q.leafLen ≤ 64 at hTotal
    omega
  step as ⟨md,hMD,hMDLen⟩
  step as ⟨forsLen,hForsLen⟩
  have hForsL : forsLen.val = q.forsLen := hForsLen.trans (congrArg Fips205.Params.forsLen hQ)
  have hFit : p.n.val + forsLen.val ≤ sigR.length := by omega
  step as ⟨endFors,hEndFors⟩
  step as ⟨forsSig,back,_,hForsSigLen,hBack⟩
  have hMdBits : p.k.val*p.a.val ≤ 8*md.length := by
    rw [hk,ha,hMDLen,hMd]
    change q.k*q.a ≤ 8*((q.k*q.a+7)/8)
    omega
  have hForSigLen : forsSig.length = p.k.val*((1+p.a.val)*p.n.val) := by
    rw [hForsSigLen,hEndFors,Nat.add_sub_cancel_left,hForsLen,Fips205.Params.forsLen,Params.spec]
    ac_rfl
  step as ⟨signedFors,hSignedForsLen,hSignedFors⟩
  step as ⟨root,hRoot⟩
  step as ⟨rootBytes,hRootBytes,hRootLen⟩
  have hLen2 : (back signedFors).length = signature.length := by
    change (back signedFors).val.length = signature.length
    rw [hBack]
    simpa [Slice.length] using hSigRLen
  step as ⟨htSig,put,_,hHtSigLen,hPut⟩
  have hHtSig' : htSig.length = p.d.val*p.spec.xmssLen := by
    rw [hHtSigLen,hLen2,hSig',hEndFors,hForsL,hd,hQ,Nat.add_sub_cancel_left]
  step as ⟨signedHt,hSignedHtLen,hSignedHt⟩
  have hRBytes : bvals r = bvals randomizerBytes := by
    rw [prefix_slice sigR r _ hR,copy_result _ _ _ _ hSigR]
    have hl : (bvals randomizerBytes).length = p.n.val := by rw [bvals_length,hRandomLen]
    have hfit : 0+(bvals randomizerBytes).length ≤ (bvals signature).length := by
      rw [hl,bvals_length,hSig']; omega
    simpa [hl] using take_after_copy (bvals signature) (bvals randomizerBytes) 0 hfit
  have hSeedBytes : bvals skSeed = (bvals sk).take q.n := by rw [prefix_slice sk skSeed _ hSeed,hn]
  have hPrfBytes : bvals skPrf = Fips205.chunk (bvals sk) q.n q.n := by
    rw [slice_bytes sk skPrf _ _ hPrf,hPkPos,hn]
    congr 1
    change 2*q.n - q.n = q.n
    omega
  have hPkBytes : bvals pk = (bvals sk).drop (2*q.n) := by rw [suffix_slice sk pk _ hPk,hPkPos,hn]
  have hPkSeedBytes : bvals pkSeed = ((bvals sk).drop (2*q.n)).take q.n := by
    rw [prefix_slice pk pkSeed _ hPkSeed,hPkBytes,hn]
  have hRandLen : ((addRand.map bvals).getD (bvals pkSeed)).length = q.n := by
    cases addRand with
    | none =>
      change (bvals pkSeed).length = q.n
      rw [bvals_length,hPkSeedLen,hn]
    | some r => simpa [bvals_length] using hRand r rfl
  have hRSpec : bvals randomizerBytes = Fips202.shake256
      (bvals skPrf ++ (addRand.map bvals).getD (bvals pkSeed) ++ bvals message) q.n := by
    rw [array_prefix_bytes randomizer randomizerBytes _ (by simpa using hRandomizerBytes),
      hRandomizer,hn,Fips205.shake256_take _ _ _ (by omega) (by decide)]
  have hHash : Fips205.digestIndices q (abytes digest) = Fips205.digestIndices q
      (Fips202.shake256 (bvals r ++ bvals pk ++ bvals message) q.digestLen) := by
    rw [hDigest,Fips205.digestIndices_hash64 _ _ hTotal]
  have hMdB : bvals md = (Fips205.digestIndices q (abytes digest)).1 := by
    rw [array_prefix_bytes digest md _ (by simpa using hMD),hMd]; rfl
  have hRB : bvals rootBytes = tree.nodeBytes p.n.val root :=
    array_prefix_bytes root rootBytes _ (by simpa using hRootBytes)
  have hSfl : (bvals signedFors).length = forsLen.val := by
    rw [bvals_length,hSignedForsLen,hForsSigLen,hEndFors,Nat.add_sub_cancel_left]
  have hEncoded : bvals (put signedHt) =
      bvals randomizerBytes ++ bvals signedFors ++ bvals signedHt := by
    have hF : bvals (back signedFors) = (bvals sigR).setSlice! p.n.val (bvals signedFors) := by
      simp [bvals,hBack]
    have hT : bvals (put signedHt) = (bvals (back signedFors)).setSlice! endFors.val (bvals signedHt) := by
      simp [bvals,hPut]
    have hrlen : (bvals randomizerBytes).length = p.n.val := by rw [bvals_length,hRandomLen]
    rw [hT,hF,copy_result _ _ _ _ hSigR,hEndFors,← hSfl,← hrlen,fill3]
    rw [bvals_length,hrlen,hSfl,bvals_length,hSignedHtLen,hHtSig',hSig',hForsL,hd,hQ]
  change bvals signedFors =
    Fips205.forsSign p.spec (bvals skSeed) (bvals pkSeed) ⟨0, treeIdx.val⟩ leaf.val (bvals md)
    at hSignedFors
  change tree.nodeBytes p.n.val root =
    Fips205.forsPkFromSig p.spec (bvals pkSeed) ⟨0, treeIdx.val⟩ leaf.val
      (bvals md) (bvals signedFors) at hRoot
  simp only [hEncoded,hRB,hSignedHt,hRoot,hSignedFors,hMdB,hQ]
  rw [hTree,hLeaf,hHash,hRBytes,hRSpec,hPrfBytes,hPkBytes,hSeedBytes,hPkSeedBytes]
  rw [hPkSeedBytes] at hRandLen
  simp [Fips205.signInternal,bvals_length,hSk,hRandLen,q]

end qum.slhdsa
