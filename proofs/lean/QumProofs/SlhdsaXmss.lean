import QumProofs.SlhdsaPaths
import QumProofs.SlhdsaWots

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length map_setSlice)

namespace qum.slhdsa.tree

private def xmssSibling (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (leaf : U32) (height : Nat) : Fips205.Bytes :=
  Fips205.xmssNode ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩ (bvals skSeed)
    (bvals pkSeed) base.spec ((leaf.val >>> height) ^^^ 1) height

private theorem xmss_sign_loop_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (leaf : U32) (signature : Slice U8) (wotsBytes : Usize) (j : U32) (wots : Fips205.Bytes)
    (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val) (hh : p.h_prime.val ≤ 9) (hLeaf : leaf.val < 512)
    (hl : signature.length = wotsBytes.val + p.h_prime.val*p.n.val) (hj : j.val ≤ p.h_prime.val)
    (hp : (bvals signature).take (wotsBytes.val+j.val*p.n.val) =
      wots ++ (List.range j.val).flatMap (xmssSibling p skSeed pkSeed base leaf)) :
    xmss_sign_loop p.n p.d p.h_prime p.a p.k skSeed pkSeed base leaf signature wotsBytes j ⦃ out =>
      out.length = signature.length ∧ bvals out =
        wots ++ (List.range p.h_prime.val).flatMap (xmssSibling p skSeed pkSeed base leaf) ⦄ := by
  unfold xmss_sign_loop
  split
  · have hj' : j.val < p.h_prime.val := by scalar_tac
    have hfit := Nat.mul_le_mul_right p.n.val (show j.val+1 ≤ p.h_prime.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hfit
    step as ⟨shifted, hShift, _⟩
    step as ⟨sibling, hSib, _⟩
    have hs : sibling.val < 2^9 := by
      rw [hSib, UScalar.val_xor, hShift]
      exact Nat.xor_lt_two_pow (lt_of_le_of_lt (Nat.shiftRight_le _ _) hLeaf) (by decide)
    have hSib' : sibling.val < 2^(32-j.val) :=
      lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega))
    step with xmss_node_spec p skSeed pkSeed base sibling j hn hk (by omega) hSib' as ⟨node, hNode⟩
    step as ⟨jUsize, hJUsize⟩
    step as ⟨bytes, hBytes⟩
    step as ⟨off, hOff⟩
    step as ⟨s, hS, hSLen⟩
    step as ⟨sig', hSig'⟩
    step as ⟨j', hJ'⟩
    have hSize : jUsize.val = j.val := by rw [hJUsize, U32.cast_Usize_val_eq]
    have hSBytes : bvals s = xmssSibling p skSeed pkSeed base leaf j.val := by
      rw [array_prefix_bytes node s _ (by simpa using hS)]
      change nodeBytes p.n.val node = _
      rw [hNode, hSib, UScalar.val_xor, hShift]
      rfl
    have hSrcLen : (bvals s).length = p.n.val := by rw [bvals_length, hSLen]
    have hpos : wotsBytes.val+j'.val*p.n.val = off.val+(bvals s).length := by
      rw [hJ', Nat.add_mul, Nat.one_mul, hSrcLen, hOff, hBytes, hSize, Nat.add_assoc]
    have hnew : (bvals sig').take (wotsBytes.val+j'.val*p.n.val) =
        wots ++ (List.range j'.val).flatMap (xmssSibling p skSeed pkSeed base leaf) := by
      rw [copy_result _ _ _ _ hSig', hpos, take_after_copy _ _ _
        (by rw [hSrcLen, bvals_length, hOff, hBytes, hSize, hl]; omega),
        hOff, hBytes, hSize, hp, hJ', List.range_succ, List.flatMap_append]
      simp [hSBytes, List.append_assoc]
    have hlen : sig'.length = signature.length := by simp [Slice.length,hSig']
    have hdec : p.h_prime.val-j'.val < p.h_prime.val-j.val := by omega
    step with xmss_sign_loop_spec p skSeed pkSeed base leaf sig' wotsBytes j' wots
      hn hk hh hLeaf (hlen.trans hl) (by omega) hnew as ⟨out, hOut, hBytesOut⟩
    exact ⟨hOut.trans hlen, hBytesOut⟩
  · have he : j.val = p.h_prime.val := by scalar_tac
    have hs : (bvals signature).length = wotsBytes.val+j.val*p.n.val := by rw [bvals_length, he, hl]
    rw [List.take_of_length_le (le_of_eq hs)] at hp
    simpa only [WP.spec_ok, true_and, he] using hp
termination_by p.h_prime.val-j.val
decreasing_by assumption

/-- Algorithm 10 writes the WOTS+ signature followed by the sibling nodes. -/
@[step] theorem xmss_sign_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (leaf : U32) (msg signature : Slice U8) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val)
    (hh : p.h_prime.val ≤ 9) (hLeaf : leaf.val < 512) (hm : msg.length = p.n.val)
    (hSig : signature.length = (2*p.n.val+3)*p.n.val+p.h_prime.val*p.n.val) :
    xmss_sign p skSeed pkSeed base leaf msg signature ⦃ out => out.length = signature.length ∧
      bvals out = Fips205.xmssSign ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩
        (bvals skSeed) (bvals pkSeed) base.spec leaf.val (bvals msg) ⦄ := by
  unfold xmss_sign
  step as ⟨len, hLen⟩
  have hb : len.val*p.n.val ≤ 2144 := Nat.mul_le_mul (by omega : len.val ≤ 67) hn
  step as ⟨wotsBytes, hWotsBytes⟩
  step as ⟨s, back, _, hSLen, hBack⟩
  step as ⟨part, hPartLen, hPart⟩
  have hlen : (back part).length = signature.length := by
    change (back part).val.length = signature.val.length
    rw [hBack part]; simp
  have hprefix : (bvals (back part)).take (wotsBytes.val+0*p.n.val) = bvals part := by
    have hL : (bvals part).length = wotsBytes.val := by rw [bvals_length,hPartLen,hSLen]
    have he : bvals (back part) = (bvals signature).setSlice! 0 (bvals part) := by
      simp [bvals,hBack part]
    have hfit : 0+(bvals part).length ≤ (bvals signature).length := by
      rw [Nat.zero_add,hL,bvals_length,hSig,hWotsBytes,hLen]; omega
    simpa [he,hL] using take_after_copy (bvals signature) (bvals part) 0 hfit
  step with xmss_sign_loop_spec p skSeed pkSeed base leaf (back part) wotsBytes 0#u32 (bvals part)
    hn hk hh hLeaf (by rw [hlen,hWotsBytes,hLen,hSig]) (by simp) (by simpa using hprefix)
    as ⟨out, hOut, hBytes⟩
  exact ⟨hOut.trans hlen, by rw [hBytes,hPart]; rfl⟩

/-- Algorithm 11 recovers the XMSS root from the WOTS+ signature and path. -/
@[step] theorem xmss_pk_from_sig_spec (p : Params) (pkSeed : Slice U8) (base : TreeAddress)
    (leaf : U32) (msg signature : Slice U8) (hn : p.n.val ≤ 32) (hn' : 0 < p.n.val)
    (hk : pkSeed.length = p.n.val) (hh : p.h_prime.val ≤ 9) (hm : msg.length = p.n.val)
    (hSig : signature.length = (2*p.n.val+3)*p.n.val+p.h_prime.val*p.n.val) :
    xmss_pk_from_sig p pkSeed base leaf msg signature ⦃ out =>
      nodeBytes p.n.val out = Fips205.xmssPkFromSig ⟨p.n.val,p.d.val,p.h_prime.val,p.a.val,p.k.val⟩
        (bvals pkSeed) base.spec leaf.val (bvals msg) (bvals signature) ⦄ := by
  unfold xmss_pk_from_sig
  step as ⟨len, hLen⟩
  have hL : len.val*p.n.val ≤ 2144 := Nat.mul_le_mul (by omega : len.val ≤ 67) hn
  step as ⟨wotsBytes, hWotsBytes⟩
  step as ⟨s, hS, hSLen⟩
  step as ⟨node, hNode⟩
  step as ⟨auth, hAuth, hAuthLen⟩
  have hLen' : auth.length = p.h_prime.val*pkSeed.length := by rw [hAuthLen,hSig,hWotsBytes,hLen,hk]; omega
  step with auth_root_spec pkSeed base TREE 0#u32 leaf node auth p.h_prime.val
    (by omega) (by omega) hLen' (by omega) as ⟨out, hOut⟩
  have hAuthBytes : bvals auth = (bvals signature).drop wotsBytes.val := by simp [bvals,hAuth]
  rw [← hk, hOut, hk, hNode, slice_bytes signature s _ _ hS, hAuthBytes, hWotsBytes, hLen]
  simp [Fips205.xmssPkFromSig, Fips205.chunk, Fips205.Params.len, TREE]

end qum.slhdsa.tree
