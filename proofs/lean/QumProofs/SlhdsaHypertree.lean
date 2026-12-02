import QumProofs.SlhdsaXmss

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length abytes_length copy_into abytes_from_slice)

namespace qum.slhdsa

def Params.spec (p : Params) : Fips205.Params :=
  ⟨p.n.val,p.d.val,p.h_prime.val,p.a.val,p.k.val⟩

@[step] theorem xmss_sig_len_spec (p : Params) (hn : p.n.val ≤ 32) (hh : p.h_prime.val ≤ 9) :
    p.xmss_sig_len ⦃ len => len.val = p.spec.xmssLen ⦄ := by
  unfold Params.xmss_sig_len
  step as ⟨len,hLen⟩
  step as ⟨height,hHeight⟩
  have hH : height.val = p.h_prime.val := by rw [hHeight,U32.cast_Usize_val_eq]
  step as ⟨nodes,hNodes⟩
  have hFit : p.n.val*nodes.val ≤ 2432 := Nat.mul_le_mul hn (by omega : nodes.val ≤ 76)
  step as ⟨out,hOut⟩
  rw [hOut,hNodes,hLen,hH,Nat.mul_comm]
  rfl

namespace tree

private theorem len_cut (p : Params) (len : Usize) (hl : len.val = p.spec.xmssLen) :
    len.val = (2*p.n.val+3)*p.n.val+p.h_prime.val*p.n.val := by
  rw [hl,Fips205.Params.xmssLen,Nat.add_mul]
  rfl

private theorem len_bound (p : Params) (len : Usize) (hl : len.val = p.spec.xmssLen)
    (hn : p.n.val ≤ 32) (hh : p.h_prime.val ≤ 9) : len.val ≤ 2432 := by
  rw [hl]
  change (2*p.n.val+3+p.h_prime.val)*p.n.val ≤ 2432
  exact Nat.mul_le_mul (show 2*p.n.val+3+p.h_prime.val ≤ 76 by omega) hn

private theorem leaf_bits (tree : U64) (n : U32) (mask : U32) (h : n.val ≤ 9)
    (hm : mask.val = 2^n.val-1) :
    ((UScalar.cast .U32 tree) &&& mask).val = tree.val % 2^n.val := by
  rw [UScalar.val_and, UScalar.cast_val_eq, hm, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.mod_mod_of_dvd
  change 2^n.val ∣ 2^32
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr (by omega)

private theorem shift_one (height shifted : U32) (hh : height.val ≤ 9)
    (hShift : shifted.val = ((1#u32).val <<< height.val) % U32.size) :
    shifted.val = 2^height.val := by
  have hfit := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [hShift,Nat.shiftLeft_eq,show (1#u32).val = 1 by rfl,Nat.one_mul,
    Nat.mod_eq_of_lt (by rw [U32.size,U32.numBits]; change 2^height.val < 4294967296; omega)]

private theorem first_root (message : Slice U8) (dst copied : Slice U8)
    (put : Slice U8 → Array U8 32#usize) (hn : message.length ≤ 32)
    (hd : dst.val = (Array.repeat 32#usize 0#u8).val)
    (hb : put = (Array.repeat 32#usize 0#u8).from_slice)
    (hc : copied.val = dst.val.setSlice! 0 message.val) :
    nodeBytes message.length (put copied) = bvals message := by
  have cp := copy_into _ _ _ _ 0 hd hc
  have h := take_after_copy (abytes (Array.repeat 32#usize 0#u8)) (bvals message) 0
    (by rw [Nat.zero_add,abytes_length,bvals_length]; exact hn)
  rw [nodeBytes,hb,abytes_from_slice _ _ cp.2,cp.1]
  simpa [bvals_length] using h

private theorem ht_verify_loop_spec (p : Params) (pkSeed : Slice U8) (tree : U64) (leaf : U32)
    (signature : Slice U8) (len : Usize) (mask : U32) (root : Array U8 32#usize) (layer : U32)
    (hn : p.n.val ≤ 32) (hn0 : 0 < p.n.val) (hk : pkSeed.length = p.n.val)
    (hh : p.h_prime.val ≤ 9) (hd : p.d.val ≤ 22)
    (hLen : len.val = p.spec.xmssLen) (hSig : signature.length = p.d.val*len.val)
    (hm : mask.val = 2^p.h_prime.val-1) :
    ht_verify_loop p.n p.d p.h_prime p.a p.k pkSeed tree leaf signature len mask root layer ⦃ out =>
      nodeBytes p.n.val out = Fips205.htRoot p.spec (bvals pkSeed) layer.val tree.val leaf.val
        (nodeBytes p.n.val root) ((bvals signature).drop (layer.val*len.val)) (p.d.val-layer.val) ⦄ := by
  unfold ht_verify_loop
  split
  · have hlt : layer.val < p.d.val := by scalar_tac
    have hFit := Nat.mul_le_mul_right len.val (show layer.val+1 ≤ p.d.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at hFit
    have hMax : p.d.val*len.val ≤ 53504 := Nat.mul_le_mul hd (len_bound p len hLen hn hh)
    step as ⟨layerSize,hLayerSize⟩
    have hL : layerSize.val = layer.val := by rw [hLayerSize,U32.cast_Usize_val_eq]
    step as ⟨pos,hPos⟩
    step as ⟨msg,hMsg,hMsgLen⟩
    step as ⟨stop,hStop⟩
    step as ⟨part,hPart,hPartLen⟩
    have hLenPart : part.length = (2*p.n.val+3)*p.n.val+p.h_prime.val*p.n.val := by
      rw [hPartLen,hStop,Nat.add_sub_cancel_left,len_cut p len hLen]
    step as ⟨next,hNext⟩
    step as ⟨t,hT⟩
    step as ⟨leaf',hLeaf',_⟩
    step as ⟨tree',hTree',_⟩
    step as ⟨layer',hLayer'⟩
    have hLeaf : leaf'.val = tree.val % 2^p.h_prime.val := by
      rw [hLeaf',hT,leaf_bits tree p.h_prime mask hh hm]
    have hDec : p.d.val-layer'.val < p.d.val-layer.val := by omega
    step with ht_verify_loop_spec p pkSeed tree' leaf' signature len mask next layer'
      hn hn0 hk hh hd hLen hSig hm as ⟨out,hOut⟩
    have hMsg' : bvals msg = nodeBytes p.n.val root :=
      array_prefix_bytes root msg _ (by simpa using hMsg)
    have hPart' : bvals part = ((bvals signature).drop (layer.val*len.val)).take len.val := by
      rw [slice_bytes signature part _ _ hPart,Fips205.chunk,hStop,Nat.add_sub_cancel_left,hPos,hL]
    rw [hOut,hNext,hLeaf,hTree',hMsg',hPart',hLayer',
      show p.d.val-layer.val = p.d.val-(layer.val+1)+1 by omega,Fips205.htRoot]
    rw [List.drop_drop,Nat.add_mul,Nat.one_mul,← hLen]
    simp [Params.spec,TreeAddress.spec,Nat.add_comm]
  · have he : p.d.val-layer.val = 0 := by scalar_tac
    simp [WP.spec_ok,he,Fips205.htRoot]
termination_by p.d.val-layer.val
decreasing_by assumption

private theorem bvals_inj (a b : Slice U8) (h : bvals a = bvals b) : a.val = b.val :=
  List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h

/-- Algorithm 13 compares the reconstructed public root with the expected root. -/
@[step] theorem ht_verify_spec (p : Params) (pkSeed : Slice U8) (tree : U64) (leaf : U32)
    (msg signature expectedRoot : Slice U8) (hn : p.n.val ≤ 32) (hn0 : 0 < p.n.val)
    (hk : pkSeed.length = p.n.val) (hh : p.h_prime.val ≤ 9) (hd : p.d.val ≤ 22)
    (hm : msg.length = p.n.val) (hr : expectedRoot.length = p.n.val)
    (hs : signature.length = p.d.val*p.spec.xmssLen) :
    ht_verify p pkSeed tree leaf msg signature expectedRoot ⦃ out =>
      out = Fips205.htVerify p.spec (bvals pkSeed) tree.val leaf.val (bvals msg)
        (bvals signature) (bvals expectedRoot) ⦄ := by
  unfold ht_verify
  step as ⟨len,hLen⟩
  step as ⟨shifted,hShift,_⟩
  have hshift := shift_one p.h_prime shifted hh hShift
  have hPos : 0 < shifted.val := by rw [hshift]; exact Nat.two_pow_pos _
  step as ⟨mask,hMask,_⟩
  have hm' : mask.val = 2^p.h_prime.val-1 := by rw [hMask,hshift]
  step as ⟨s,put,hS,hPut⟩
  step as ⟨buf,hBuf⟩
  have hRoot : nodeBytes p.n.val (put buf) = bvals msg := by
    rw [← hm]; exact first_root msg s buf put (by omega) hS hPut hBuf
  step with ht_verify_loop_spec p pkSeed tree leaf signature len mask (put buf) 0#u32
    hn hn0 hk hh hd hLen (by rwa [hLen]) hm' as ⟨root,hOut⟩
  step as ⟨r,hR,hRLen⟩
  step as ⟨out,hDec⟩
  have he : bvals r = Fips205.htRoot p.spec (bvals pkSeed) 0 tree.val leaf.val (bvals msg)
      (bvals signature) p.d.val := by
    rw [array_prefix_bytes root r _ (by simpa using hR)]
    change nodeBytes p.n.val root = _
    simpa [hRoot] using hOut
  change out = (Fips205.htRoot p.spec (bvals pkSeed) 0 tree.val leaf.val (bvals msg)
    (bvals signature) p.d.val == bvals expectedRoot)
  rw [← he]
  cases out
  · apply Eq.symm (beq_eq_false_iff_ne.mpr ?_)
    intro h
    exact Bool.noConfusion (hDec.mpr (bvals_inj _ _ h))
  · apply Eq.symm (beq_iff_eq.mpr ?_)
    exact congrArg (List.map (fun b : U8 => b.val)) (hDec.mp rfl)

private theorem sign_layer_root (p : Params) (pkSeed : Slice U8) (base : TreeAddress)
    (leaf : U32) (msg sig : Slice U8) (root : Array U8 32#usize) (next : U32)
    (hn : p.n.val ≤ 32) (hn0 : 0 < p.n.val) (hk : pkSeed.length = p.n.val)
    (hh : p.h_prime.val ≤ 9) (hMsg : msg.length = p.n.val)
    (hs : sig.length = (2*p.n.val+3)*p.n.val+p.h_prime.val*p.n.val) :
    (if next < p.d then xmss_pk_from_sig p pkSeed base leaf msg sig else ok root) ⦃ out =>
      nodeBytes p.n.val out = if next.val < p.d.val then
        Fips205.xmssPkFromSig p.spec (bvals pkSeed) base.spec leaf.val (bvals msg) (bvals sig)
        else nodeBytes p.n.val root ⦄ := by
  split
  · have h : next.val < p.d.val := by scalar_tac
    rw [ite_eq_left h]
    exact xmss_pk_from_sig_spec p pkSeed base leaf msg sig hn hn0 hk hh hMsg hs
  · have h : ¬next.val < p.d.val := by scalar_tac
    simp [WP.spec_ok,h]

private theorem ht_sign_loop_spec (p : Params) (skSeed pkSeed : Slice U8) (tree : U64) (leaf : U32)
    (signature : Slice U8) (len : Usize) (mask : U32) (root : Array U8 32#usize) (layer : U32)
    (hn : p.n.val ≤ 32) (hn0 : 0 < p.n.val) (hk : pkSeed.length = p.n.val)
    (hh : p.h_prime.val ≤ 9) (hd : p.d.val ≤ 22) (hLeaf : leaf.val < 512)
    (hLen : len.val = p.spec.xmssLen) (hSig : signature.length = p.d.val*len.val)
    (hm : mask.val = 2^p.h_prime.val-1) :
    ht_sign_loop p.n p.d p.h_prime p.a p.k skSeed pkSeed tree leaf signature len mask root layer ⦃ out =>
      out.length = signature.length ∧ bvals out = (bvals signature).take (layer.val*len.val) ++
        Fips205.htSignFrom p.spec (bvals skSeed) (bvals pkSeed) layer.val tree.val leaf.val
          (nodeBytes p.n.val root) (p.d.val-layer.val) ⦄ := by
  unfold ht_sign_loop
  split
  · have hlt : layer.val < p.d.val := by scalar_tac
    have hFit := Nat.mul_le_mul_right len.val (show layer.val+1 ≤ p.d.val by omega)
    rw [Nat.add_mul,Nat.one_mul] at hFit
    have hMax : p.d.val*len.val ≤ 53504 := Nat.mul_le_mul hd (len_bound p len hLen hn hh)
    step as ⟨layerSize,hLayerSize⟩
    have hL : layerSize.val = layer.val := by rw [hLayerSize,U32.cast_Usize_val_eq]
    step as ⟨pos,hPos⟩
    step as ⟨stop,hStop⟩
    step as ⟨part,put,_,hPartLen,hPut⟩
    step as ⟨msg,hMsg,hMsgLen⟩
    have hpLen : part.length = len.val := by rw [hPartLen,hStop,Nat.add_sub_cancel_left]
    have hPart : part.length = (2*p.n.val+3)*p.n.val+p.h_prime.val*p.n.val :=
      hpLen.trans (len_cut p len hLen)
    step as ⟨signed,hSignedLen,hSigned⟩
    step as ⟨layer',hLayer'⟩
    step with sign_layer_root p pkSeed ⟨layer,tree⟩ leaf msg signed root layer'
      hn hn0 hk hh hMsgLen (hSignedLen.trans hPart) as ⟨next,hNext⟩
    step as ⟨t,hT⟩
    step as ⟨leaf',hLeaf',_⟩
    step as ⟨tree',hTree',_⟩
    have hLeaf'Eq : leaf'.val = tree.val % 2^p.h_prime.val := by
      rw [hLeaf',hT,leaf_bits tree p.h_prime mask hh hm]
    have hLeafBound : leaf'.val < 512 := by
      rw [hLeaf'Eq]
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hh)
    have hLen' : (put signed).length = signature.length := by
      change (put signed).val.length = signature.val.length
      rw [hPut]; simp
    have hDec : p.d.val-layer'.val < p.d.val-layer.val := by omega
    step with ht_sign_loop_spec p skSeed pkSeed tree' leaf' (put signed) len mask next layer'
      hn hn0 hk hh hd hLeafBound hLen (hLen'.trans hSig) hm as ⟨out,hOutLen,hOut⟩
    refine ⟨hOutLen.trans hLen', ?_⟩
    have hMsgBytes : bvals msg = nodeBytes p.n.val root :=
      array_prefix_bytes root msg _ (by simpa using hMsg)
    have hSignedBytes : (bvals signed).length = len.val := by rw [bvals_length,hSignedLen,hpLen]
    have hNewPos : layer'.val*len.val = pos.val+(bvals signed).length := by
      rw [hLayer',Nat.add_mul,Nat.one_mul,hSignedBytes,hPos,hL]
    have hPrefix : (bvals (put signed)).take (layer'.val*len.val) =
        (bvals signature).take (layer.val*len.val) ++ bvals signed := by
      have he : bvals (put signed) = (bvals signature).setSlice! pos.val (bvals signed) := by
        simp [bvals,hPut]
      rw [he,hNewPos,take_after_copy _ _ _ (by rw [hSignedBytes,bvals_length,hPos,hL,hSig]; exact hFit),
        hPos,hL]
    rw [hOut,hPrefix,hSigned,hMsgBytes,hLayer',hLeaf'Eq,hTree',
      show p.d.val-layer.val = p.d.val-(layer.val+1)+1 by omega,Fips205.htSignFrom]
    by_cases h : layer.val+1 < p.d.val
    · have hne : p.d.val-(layer.val+1) ≠ 0 := by omega
      rw [hNext,hLayer',ite_eq_left h,hSigned,hMsgBytes]
      simp [Params.spec,TreeAddress.spec,hne,List.append_assoc]
    · have he : p.d.val-(layer.val+1) = 0 := by omega
      simp [Params.spec,TreeAddress.spec,he,Fips205.htSignFrom]
  · have he : p.d.val-layer.val = 0 := by scalar_tac
    have hFit : (bvals signature).length ≤ layer.val*len.val := by
      rw [bvals_length,hSig]
      exact Nat.mul_le_mul_right _ (by scalar_tac)
    simp [WP.spec_ok,he,Fips205.htSignFrom,List.take_of_length_le hFit]
termination_by p.d.val-layer.val
decreasing_by assumption

/-- Algorithm 12 writes the XMSS signatures in layer order. -/
@[step] theorem ht_sign_spec (p : Params) (skSeed pkSeed : Slice U8) (tree : U64) (leaf : U32)
    (msg signature : Slice U8) (hn : p.n.val ≤ 32) (hn0 : 0 < p.n.val) (hk : pkSeed.length = p.n.val)
    (hh : p.h_prime.val ≤ 9) (hd : p.d.val ≤ 22) (hLeaf : leaf.val < 512)
    (hm : msg.length = p.n.val) (hs : signature.length = p.d.val*p.spec.xmssLen) :
    ht_sign p skSeed pkSeed tree leaf msg signature ⦃ out => out.length = signature.length ∧
      bvals out = Fips205.htSign p.spec (bvals skSeed) (bvals pkSeed) tree.val leaf.val (bvals msg) ⦄ := by
  unfold ht_sign
  step as ⟨len,hLen⟩
  step as ⟨shifted,hShift,_⟩
  have hShift' := shift_one p.h_prime shifted hh hShift
  have hPos : 0 < shifted.val := by rw [hShift']; exact Nat.two_pow_pos _
  step as ⟨mask,hMask,_⟩
  have hMask' : mask.val = 2^p.h_prime.val-1 := by rw [hMask,hShift']
  step as ⟨s,put,hS,hPut⟩
  step as ⟨buf,hBuf⟩
  have hRoot : nodeBytes p.n.val (put buf) = bvals msg := by
    rw [← hm]; exact first_root msg s buf put (by omega) hS hPut hBuf
  step with ht_sign_loop_spec p skSeed pkSeed tree leaf signature len mask (put buf) 0#u32
    hn hn0 hk hh hd hLeaf hLen (by rwa [hLen]) hMask' as ⟨out,hOutLen,hOut⟩
  refine ⟨hOutLen, ?_⟩
  simpa [Fips205.htSign,Params.spec,hRoot] using hOut

end tree
end qum.slhdsa
