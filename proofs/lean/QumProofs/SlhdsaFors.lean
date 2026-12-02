import QumProofs.SlhdsaPaths
import QumProofs.SlhdsaWots

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length abytes_length abytes_from_slice copy_into)

namespace qum.slhdsa.tree

private def forsRootChunk (pkSeed sig : Fips205.Bytes) (base : Fips205.TreeAddress)
    (keyPair a n : Nat) (indices : List Nat) (i : Nat) : Fips205.Bytes :=
  let idx := i * 2^a + indices[i]!
  let pos := i * (1+a) * n
  let leaf := Fips205.hash pkSeed (Fips205.address base 3 keyPair 0 idx) (Fips205.chunk sig pos n)
  Fips205.authRoot pkSeed base 3 keyPair 1 idx leaf (Fips205.chunk sig (pos+n) (a*n)) a

private theorem fors_index_bound (i a digit : Nat) (hi : i < 35) (ha : a ≤ 14)
    (hd : digit < 2^a) :
    i*2^a + digit < 35*16384 := by
  have hPow : 2^a ≤ 16384 := Nat.pow_le_pow_right (by decide) ha
  have hProd := Nat.mul_le_mul (show i+1 ≤ 35 by omega) hPow
  rw [Nat.add_mul, Nat.one_mul] at hProd
  omega

private theorem fors_index_shift (i a out : U32) (h : out.val = (i.val <<< a.val) % U32.size)
    (hi : i.val < 35) (ha : a.val ≤ 14) : out.val = i.val * 2^a.val := by
  have hBound := fors_index_bound i.val a.val 0 hi ha (Nat.two_pow_pos _)
  rw [h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
    rw [U32.size, U32.numBits]
    change i.val*2^a.val < 4294967296
    omega)]

private theorem fors_pk_from_sig_loop_spec (a : U32) (count : Usize) (pkSeed : Slice U8)
    (base : TreeAddress) (keyPair : U32) (signature : Slice U8) (n len : Usize)
    (indices : Array U32 35#usize) (roots : Array U8 1120#usize) (i : Usize) (idxs : List Nat)
    (ha : a.val ≤ 14) (hc : count.val ≤ 35) (hn : n.val ≤ 32) (hN : 0 < n.val)
    (hk : pkSeed.length = n.val) (hl : len.val = (1+a.val)*n.val)
    (hsig : signature.length = count.val*len.val) (hi : i.val ≤ count.val)
    (hIdx : (advals indices).take count.val = idxs)
    (hDigits : ∀ j < count.val, idxs[j]! < 2^a.val)
    (hp : (abytes roots).take (i.val*n.val) = (List.range i.val).flatMap
      (forsRootChunk (bvals pkSeed) (bvals signature) base.spec keyPair.val a.val n.val idxs)) :
    fors_pk_from_sig_loop a count pkSeed base keyPair signature n len indices roots i ⦃ out =>
      (abytes out).take (count.val*n.val) = (List.range count.val).flatMap
        (forsRootChunk (bvals pkSeed) (bvals signature) base.spec keyPair.val a.val n.val idxs) ⦄ := by
  unfold fors_pk_from_sig_loop
  split
  · have hi' : i.val < count.val := by scalar_tac
    have hMaxLen : len.val ≤ 480 := by
      rw [hl]
      exact Nat.mul_le_mul (show 1+a.val ≤ 15 by omega) hn
    have hFit := Nat.mul_le_mul_right len.val (show i.val+1 ≤ count.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hFit
    have hFit' := Nat.mul_le_mul_right n.val (show i.val+1 ≤ count.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hFit'
    have hMax : count.val*n.val ≤ 1120 := Nat.mul_le_mul hc hn
    have hSigMax : count.val*len.val ≤ 16800 := Nat.mul_le_mul hc hMaxLen
    have hn' : pkSeed.length ≤ 32 := hk ▸ hn
    have hn0 : 0 < pkSeed.length := hk ▸ hN
    have hNoOver : n.val ≤ len.val := by
      rw [hl, Nat.add_mul,Nat.one_mul]; omega
    step as ⟨pos, hPos⟩
    step as ⟨iw, hIw⟩
    have hiw : iw.val = i.val := by rw [hIw, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨shifted, hShifted, _⟩
    have hShift : shifted.val = i.val*2^a.val := by
      rw [fors_index_shift iw a shifted hShifted (by omega) ha, hiw]
    step as ⟨digit, hDigit⟩
    have hd : digit.val = idxs[i.val]! := by
      rw [hDigit]
      exact digit_at indices idxs _ _ hi' hc hIdx
    have hIdxBound := fors_index_bound i.val a.val digit.val (by omega) ha
      (by rw [hd]; exact hDigits i.val hi')
    step as ⟨idx, hIndex⟩
    step as ⟨adrs, hADRS⟩
    step as ⟨mid, hMid⟩
    step as ⟨leafSig, hLeafSig, _⟩
    step as ⟨node, hNode⟩
    step as ⟨stop, hStop⟩
    step as ⟨auth, hAuth, hAuthLen⟩
    have hALen : auth.length = a.val*pkSeed.length := by
      rw [hAuthLen, hMid,hStop,hl,hk,Nat.add_mul,Nat.one_mul]; omega
    step with auth_root_spec pkSeed base FORS_TREE keyPair idx node auth a.val hn' hn0 hALen
      (by omega) as ⟨root,hRoot⟩
    step as ⟨dst, put, hDst, hPut⟩
    step as ⟨off, hOff⟩
    step as ⟨src, hSrc, hSrcLen⟩
    case h =>
      change n.val ≤ root.to_slice.length
      rw [Slice.length,Array.val_to_slice,qum.len_arr]
      exact hn
    step as ⟨result, hResult⟩
    case h =>
      have hDstLen : dst.length = 1120 := by simp [Slice.length,hDst]
      rw [hOff,hSrcLen,hDstLen]
      omega
    step as ⟨j, hj⟩
    have hpos : pos.val = i.val*(1+a.val)*n.val := by rw [hPos,hl,Nat.mul_assoc]
    have hLBytes : bvals leafSig = Fips205.chunk (bvals signature) pos.val n.val := by
      rw [slice_bytes signature leafSig _ _ hLeafSig,hMid]; simp
    have hABytes : bvals auth = Fips205.chunk (bvals signature) (pos.val+n.val) (a.val*n.val) := by
      rw [slice_bytes signature auth _ _ hAuth,hMid,hStop,hl,Nat.add_mul,Nat.one_mul]
      congr 1
      omega
    have hBytes : bvals src = forsRootChunk (bvals pkSeed) (bvals signature)
        base.spec keyPair.val a.val n.val idxs i.val := by
      rw [array_prefix_bytes root src _ (by simpa using hSrc)]
      change nodeBytes n.val root = _
      rw [← hk,hRoot,hNode,hADRS,hLBytes,hABytes,hIndex,hShift,hd,hpos]
      simp [forsRootChunk,FORS_TREE,hk]
    have hPart : (bvals src).length = n.val := by rw [bvals_length,hSrcLen]
    have hNewPos : j.val*n.val = off.val+(bvals src).length := by
      rw [hj,Nat.add_mul,Nat.one_mul,hOff,hPart]
    have hNew : (abytes (put result)).take (j.val*n.val) = (List.range j.val).flatMap
        (forsRootChunk (bvals pkSeed) (bvals signature) base.spec keyPair.val a.val n.val idxs) := by
      have hCopy := copy_into _ _ _ _ off.val hDst hResult
      rw [hPut,abytes_from_slice _ _ hCopy.2,hCopy.1,hNewPos,take_after_copy _ _ _
        (by rw [abytes_length,hPart,hOff]; change i.val*n.val+n.val ≤ 1120; omega),
        hOff,hp,hj,List.range_succ,List.flatMap_append]
      simp [hBytes]
    have hdec : count.val-j.val < count.val-i.val := by omega
    exact fors_pk_from_sig_loop_spec a count pkSeed base keyPair signature n len indices (put result)
      j idxs ha hc hn hN hk hl hsig (by omega) hIdx hDigits hNew
  · have he : i.val = count.val := by scalar_tac
    simpa only [WP.spec_ok,he] using hp
termination_by count.val-i.val
decreasing_by assumption

private theorem indices_prefix (indices : Array U32 35#usize) (s : Slice U32)
    (back : Slice U32 → Array U32 35#usize) (count : Nat)
    (hl : s.length = count) (hc : count ≤ 35)
    (hb : (back s).val = indices.val.setSlice! 0 s.val) :
    (advals (back s)).take count = dvals s := by
  have hs : (dvals s).length = count := by rw [dvals_length,hl]
  have hh : 0+(dvals s).length ≤ (advals indices).length := by
    rw [hs,advals_length,Nat.zero_add]; exact hc
  rw [advals_write indices _ _ 0 hb]
  simpa only [hs,Nat.zero_add,List.take_zero,List.nil_append] using take_after_copy _ _ _ hh

/-- Algorithm 17, including the FORS index decoding and root compression. -/
@[step] theorem fors_pk_from_sig_spec (p : Params) (pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (digest signature : Slice U8) (ha : p.a.val ≤ 14) (hc : p.k.val ≤ 35)
    (hn : p.n.val ≤ 32) (hn0 : 0 < p.n.val) (hk : pkSeed.length = p.n.val)
    (hd : p.k.val*p.a.val ≤ 8*digest.length)
    (hs : signature.length = p.k.val*((1+p.a.val)*p.n.val)) :
    fors_pk_from_sig p pkSeed base keyPair digest signature ⦃ out =>
      nodeBytes p.n.val out = Fips205.forsPkFromSig ⟨p.n.val,p.d.val,p.h_prime.val,p.a.val,p.k.val⟩
        (bvals pkSeed) base.spec keyPair.val (bvals digest) (bvals signature) ⦄ := by
  unfold fors_pk_from_sig
  step as ⟨a, hA⟩
  have hA' : a.val = p.a.val := by rw [hA,U32.cast_Usize_val_eq]
  step as ⟨stride, hStride⟩
  have hFit : stride.val*p.n.val ≤ 480 := Nat.mul_le_mul (show stride.val ≤ 15 by scalar_tac) hn
  step as ⟨len,hLen⟩
  have hlen : len.val = (1+p.a.val)*p.n.val := by scalar_tac
  step as ⟨aw,hAw⟩
  have hAw' : aw.val = p.a.val := by rw [hAw,U32.cast_Usize_val_eq]
  step as ⟨s,back,_,hSLen,hBack⟩
  step with base_2b_spec digest aw s (by omega) (by omega) (by rwa [hSLen,hAw'])
    as ⟨v,hVLen,hV⟩
  have hIdx := indices_prefix _ _ back p.k.val (hVLen.trans hSLen) hc (hBack v)
  rw [hV,hAw',hSLen] at hIdx
  have hDigits : ∀ j < p.k.val, (Fips205.base2b (bvals digest) p.a.val p.k.val)[j]! < 2^p.a.val := by
    intro j hj
    rw [Fips205.base2b_get _ _ _ _ hj]
    exact Fips205.digit_lt _ _ _
  step with fors_pk_from_sig_loop_spec p.a p.k pkSeed base keyPair signature p.n len (back v)
    _ 0#usize _ ha hc hn hn0 hk hlen (by rwa [hlen]) (by simp) hIdx hDigits (by simp)
    as ⟨roots,hRoots⟩
  step as ⟨adrs,hAdrs⟩
  have hBytes : p.k.val*p.n.val ≤ 1120 := Nat.mul_le_mul hc hn
  have hn' : pkSeed.length ≤ 32 := hk ▸ hn
  step as ⟨size,hSize⟩
  step as ⟨t,hT,_⟩
  step as ⟨out,hOut⟩
  rw [← hk,hOut,hAdrs,array_prefix_bytes roots t _ (by simpa using hT),hSize,hRoots]
  simp only [Fips205.forsPkFromSig,FORS_ROOTS,hk]
  rfl

private def forsSibling (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (idx height : Nat) : Fips205.Bytes :=
  Fips205.forsNode ⟨p.n.val,p.d.val,p.h_prime.val,p.a.val,p.k.val⟩ (bvals skSeed) (bvals pkSeed)
    base.spec keyPair.val ((idx >>> height) ^^^ 1) height

private theorem fors_path_loop_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (signature : Slice U8) (pos : Usize) (index j : U32) (written : Fips205.Bytes)
    (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val) (ha : p.a.val ≤ 14)
    (hj : j.val ≤ p.a.val) (hl : pos.val+(1+p.a.val)*p.n.val ≤ signature.length)
    (hp : (bvals signature).take (pos.val+(1+j.val)*p.n.val) =
      written ++ (List.range j.val).flatMap (forsSibling p skSeed pkSeed base keyPair index.val)) :
    fors_sign_loop0_loop0 p.n p.d p.h_prime p.a p.k skSeed pkSeed base keyPair signature
      p.n pos index j ⦃ out => out.length = signature.length ∧
        (bvals out).take (pos.val+(1+p.a.val)*p.n.val) =
        written ++ (List.range p.a.val).flatMap (forsSibling p skSeed pkSeed base keyPair index.val) ⦄ := by
  unfold fors_sign_loop0_loop0
  split
  · have hj' : j.val < p.a.val := by scalar_tac
    have hFit := Nat.mul_le_mul_right p.n.val (show 1+(j.val+1) ≤ 1+p.a.val by omega)
    rw [← Nat.add_assoc, Nat.add_mul (1+j.val), Nat.one_mul] at hFit
    step as ⟨shifted,hShift,_⟩
    step as ⟨sibling,hSibling,_⟩
    have hsib : sibling.val < 2^(32-j.val) := by
      rw [hSibling,UScalar.val_xor,hShift]
      apply Nat.xor_lt_two_pow
      · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
          show 32-j.val+j.val = 32 by omega]
        exact index.bv.isLt
      · exact lt_of_lt_of_le (by decide : 1 < 2^1)
          (Nat.pow_le_pow_right (by decide) (by omega))
    step with fors_node_spec p skSeed pkSeed base keyPair sibling j hn hk (by omega) hsib
      as ⟨node,hNode⟩
    step as ⟨jSize,hJSize⟩
    have hjSize : jSize.val = j.val := by rw [hJSize, U32.cast_Usize_val_eq]
    step as ⟨chunk,hChunk⟩
    have hSmall : chunk.val*p.n.val ≤ 480 := Nat.mul_le_mul (show chunk.val ≤ 15 by scalar_tac) hn
    step as ⟨bytes,hBytes⟩
    step as ⟨off,hOff⟩
    step as ⟨s,hS,hSLen⟩
    step as ⟨sig',hSig'⟩
    step as ⟨j',hJ'⟩
    have hLength : sig'.length = signature.length := by simp [Slice.length,hSig']
    have hPart : (bvals s).length = p.n.val := by rw [bvals_length,hSLen]
    have hOffset : off.val = pos.val+(1+j.val)*p.n.val := by rw [hOff,hBytes,hChunk,hjSize]
    have hP : pos.val+(1+j'.val)*p.n.val = off.val+(bvals s).length := by
      rw [hJ',hPart,hOffset,← Nat.add_assoc 1 j.val 1,Nat.add_mul (1+j.val),Nat.one_mul,Nat.add_assoc]
    have hAuth : bvals s = forsSibling p skSeed pkSeed base keyPair index.val j.val := by
      rw [array_prefix_bytes node s _ (by simpa using hS)]
      change nodeBytes p.n.val node = _
      rw [hNode,hSibling,UScalar.val_xor,hShift]
      rfl
    have hp' : (bvals sig').take (pos.val+(1+j'.val)*p.n.val) =
        written ++ (List.range j'.val).flatMap (forsSibling p skSeed pkSeed base keyPair index.val) := by
      rw [copy_result _ _ _ _ hSig',hP,take_after_copy _ _ _
        (by rw [hPart,bvals_length,hOffset]; omega),hOffset,hp,hJ',List.range_succ,List.flatMap_append]
      simp [hAuth,List.append_assoc]
    have hdec : p.a.val-j'.val < p.a.val-j.val := by omega
    step with fors_path_loop_spec p skSeed pkSeed base keyPair sig' pos index j' written hn hk ha
      (by omega) (by rwa [hLength]) hp' as ⟨out,hLen,hOut⟩
    exact ⟨hLen.trans hLength,hOut⟩
  · have he : j.val = p.a.val := by scalar_tac
    simpa only [WP.spec_ok,true_and,he] using hp
termination_by p.a.val-j.val
decreasing_by assumption

private def forsSigChunk (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (indices : List Nat) (i : Nat) : Fips205.Bytes :=
  let idx := i * 2^p.a.val + indices[i]!
  Fips205.forsSkGen (bvals skSeed) (bvals pkSeed) base.spec keyPair.val idx ++
    (List.range p.a.val).flatMap (forsSibling p skSeed pkSeed base keyPair idx)

private theorem fors_sign_loop_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (signature : Slice U8) (len : Usize) (indices : Array U32 35#usize)
    (i : Usize) (idxs : List Nat) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val)
    (ha : p.a.val ≤ 14) (hc : p.k.val ≤ 35) (hl : len.val = (1+p.a.val)*p.n.val)
    (hs : signature.length = p.k.val*len.val) (hi : i.val ≤ p.k.val)
    (hIdx : (advals indices).take p.k.val = idxs)
    (hDigits : ∀ j < p.k.val, idxs[j]! < 2^p.a.val)
    (hp : (bvals signature).take (i.val*len.val) =
      (List.range i.val).flatMap (forsSigChunk p skSeed pkSeed base keyPair idxs)) :
    fors_sign_loop0 p.n p.d p.h_prime p.a p.k skSeed pkSeed base keyPair signature p.n len indices i
      ⦃ out => out.length = signature.length ∧
        bvals out = (List.range p.k.val).flatMap (forsSigChunk p skSeed pkSeed base keyPair idxs) ⦄ := by
  unfold fors_sign_loop0
  split
  · have hi' : i.val < p.k.val := by scalar_tac
    have hm : len.val ≤ 480 := by
      rw [hl]
      exact Nat.mul_le_mul (show 1+p.a.val ≤ 15 by omega) hn
    have hLen := Nat.mul_le_mul hc hm
    have hFit := Nat.mul_le_mul_right len.val (show i.val+1 ≤ p.k.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at hFit
    have hPk : pkSeed.length ≤ 32 := hk ▸ hn
    have hn' : p.n.val ≤ len.val := by rw [hl,Nat.add_mul,Nat.one_mul]; omega
    step as ⟨pos,hPos⟩
    step as ⟨i32,hI32⟩
    have hi32 : i32.val = i.val := by
      rw [hI32, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨shift,hShift,_⟩
    have hShift' : shift.val = i.val*2^p.a.val := by
      rw [fors_index_shift i32 p.a shift hShift (by omega) ha,hi32]
    step as ⟨digit,hDigit⟩
    have hd : digit.val = idxs[i.val]! := by rw [hDigit]; exact digit_at indices idxs _ _ hi' hc hIdx
    have hIdxBound := fors_index_bound i.val p.a.val digit.val (by omega) ha
      (by rw [hd]; exact hDigits _ hi')
    step as ⟨idx,hIndex⟩
    step as ⟨sk,hSk⟩
    step as ⟨node,hNode,hNodeLen⟩
    step as ⟨sig',hSig'⟩
    step
    step
    have hSigLen : sig'.length = signature.length := by simp [Slice.length,hSig']
    let written := (bvals signature).take pos.val ++ bvals node
    have hPrefix : (bvals sig').take (pos.val+(1+(0#u32).val)*p.n.val) =
        written ++ (List.range (0#u32).val).flatMap (forsSibling p skSeed pkSeed base keyPair idx.val) := by
      have hb : (bvals node).length = p.n.val := by rw [bvals_length,hNodeLen]
      have he := take_after_copy (bvals signature) (bvals node) pos.val
        (by rw [hb,bvals_length,hPos,hs]; omega)
      simpa [written,copy_result _ _ _ _ hSig',hb] using he
    have hRoom : pos.val+(1+p.a.val)*p.n.val ≤ sig'.length := by rw [hPos,← hl,hSigLen,hs]; exact hFit
    step with fors_path_loop_spec p skSeed pkSeed base keyPair sig' pos idx 0#u32 written hn hk ha
      (by simp) hRoom hPrefix as ⟨sig'',hSigLen',hPath⟩
    step as ⟨j,hj⟩
    have hSigLen'' : sig''.length = signature.length := hSigLen'.trans hSigLen
    have hnode : bvals node = Fips205.forsSkGen (bvals skSeed) (bvals pkSeed) base.spec keyPair.val idx.val := by
      rw [array_prefix_bytes sk node _ (by simpa using hNode)]
      exact hk ▸ hSk
    have hNext : (bvals sig'').take (j.val*len.val) =
        (List.range j.val).flatMap (forsSigChunk p skSeed pkSeed base keyPair idxs) := by
      rw [hj,Nat.add_mul,Nat.one_mul,← hPos,hl,hPath,List.range_succ,List.flatMap_append]
      simp only [hPos,hp,hnode,hIndex,hShift',hd,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        forsSigChunk,List.append_assoc]
    have hdec : p.k.val-j.val < p.k.val-i.val := by omega
    step with fors_sign_loop_spec p skSeed pkSeed base keyPair sig'' len indices j idxs hn hk ha hc hl
      (hSigLen''.trans hs) (by omega) hIdx hDigits hNext as ⟨out,hOut,hResult⟩
    exact ⟨hOut.trans hSigLen'',hResult⟩
  · have he : i.val = p.k.val := by scalar_tac
    have hb : (bvals signature).length = i.val*len.val := by rw [bvals_length,he,hs]
    rw [List.take_of_length_le (le_of_eq hb)] at hp
    simpa only [WP.spec_ok,true_and,he] using hp
termination_by p.k.val-i.val
decreasing_by assumption

/-- Algorithm 16 writes each FORS secret value and its authentication path. -/
@[step] theorem fors_sign_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (digest signature : Slice U8) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val)
    (ha : p.a.val ≤ 14) (hc : p.k.val ≤ 35) (hd : p.k.val*p.a.val ≤ 8*digest.length)
    (hs : signature.length = p.k.val*((1+p.a.val)*p.n.val)) :
    fors_sign p skSeed pkSeed base keyPair digest signature ⦃ out => out.length = signature.length ∧
      bvals out = Fips205.forsSign ⟨p.n.val,p.d.val,p.h_prime.val,p.a.val,p.k.val⟩ (bvals skSeed)
        (bvals pkSeed) base.spec keyPair.val (bvals digest) ⦄ := by
  unfold fors_sign
  step as ⟨width,hWidth⟩
  have hW : width.val = p.a.val := by rw [hWidth,U32.cast_Usize_val_eq]
  step as ⟨count,hCount⟩
  have hFit : count.val*p.n.val ≤ 480 := Nat.mul_le_mul (show count.val ≤ 15 by scalar_tac) hn
  step as ⟨len,hLen⟩
  have hL : len.val = (1+p.a.val)*p.n.val := by scalar_tac
  step as ⟨a,hA⟩
  have hA' : a.val = p.a.val := by rw [hA,U32.cast_Usize_val_eq]
  step as ⟨s,back,_,hSLen,hBack⟩
  step with base_2b_spec digest a s (by omega) (by omega) (by rwa [hSLen,hA'])
    as ⟨v,hVLen,hV⟩
  have hIdx := indices_prefix _ _ back p.k.val (hVLen.trans hSLen) hc (hBack v)
  rw [hV,hA',hSLen] at hIdx
  have hDigits : ∀ j < p.k.val, (Fips205.base2b (bvals digest) p.a.val p.k.val)[j]! < 2^p.a.val := by
    intro j hj
    rw [Fips205.base2b_get _ _ _ _ hj]
    exact Fips205.digit_lt _ _ _
  step with fors_sign_loop_spec p skSeed pkSeed base keyPair signature len (back v) 0#usize _ hn hk
    ha hc hL (by rwa [hL]) (by simp) hIdx hDigits (by simp) as ⟨out,hOut,hBytes⟩
  exact ⟨hOut,hBytes⟩

end qum.slhdsa.tree
