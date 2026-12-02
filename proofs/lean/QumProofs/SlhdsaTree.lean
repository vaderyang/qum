import QumProofs.SlhdsaChain

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length abytes_length copy_into abytes_from_slice abytes_setSlice)

namespace qum.slhdsa.tree

private def wotsEndpoint (skSeed pkSeed : Fips205.Bytes) (base : Fips205.TreeAddress)
    (keyPair i : Nat) : Fips205.Bytes :=
  Fips205.chain pkSeed base keyPair i 0 (Fips205.wotsSk skSeed pkSeed base keyPair i) 15

private theorem wots_pk_gen_loop_spec (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (n len : Usize) (endpoints : Array U8 2144#usize) (i : Usize)
    (hn : n.val ≤ 32) (hk : pkSeed.length = n.val) (hlen : len.val ≤ 67) (hi : i.val ≤ len.val)
    (hp : (abytes endpoints).take (i.val * n.val) =
      (List.range i.val).flatMap (wotsEndpoint (bvals skSeed) (bvals pkSeed) base.spec keyPair.val)) :
    wots_pk_gen_loop skSeed pkSeed base keyPair n len endpoints i ⦃ out =>
      (abytes out).take (len.val * n.val) =
        (List.range len.val).flatMap (wotsEndpoint (bvals skSeed) (bvals pkSeed) base.spec keyPair.val) ⦄ := by
  unfold wots_pk_gen_loop
  split
  · rename_i hlt
    have hib : i.val < len.val := by scalar_tac
    have hmul : (i.val + 1) * n.val ≤ 2144 := calc
      _ ≤ len.val * n.val := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 67 * 32 := Nat.mul_le_mul hlen hn
    have hcap : i.val * n.val + n.val ≤ 2144 := by rwa [Nat.add_mul, Nat.one_mul] at hmul
    have hpk : pkSeed.length ≤ 32 := hk ▸ hn
    step as ⟨chainIndex, hChainIndex⟩
    step as ⟨x, hx⟩
    step as ⟨chainIndex', hChainIndex'⟩
    step as ⟨s, back, hs, hsLen, hsBack⟩
    step as ⟨value, hvalueLen, hvalue⟩
    step as ⟨dst, put, hDst, hPut⟩
    step as ⟨off, hOff⟩
    step as ⟨src, hSrc, hSrcLen⟩
    step as ⟨copied, hc⟩
    step
    step
    step as ⟨i', hi'⟩
    have hbytes : bvals src =
        wotsEndpoint (bvals skSeed) (bvals pkSeed) base.spec keyPair.val i.val := by
      have hsrc' : bvals src = bvals value := by
        rw [array_prefix_bytes (back value) src _ (by simpa using hSrc)]
        rw [abytes_setSlice x _ 0 value (hsBack value), ← hsLen, ← hvalueLen, ← bvals_length value,
          ← Nat.zero_add (bvals value).length, take_after_copy _ _ _
            (by rw [abytes_length, bvals_length, hvalueLen, hsLen, Nat.zero_add]; exact hn)]
        simp
      have hinput : bvals s = nodeBytes pkSeed.length x := by
        rw [array_prefix_bytes x s _ (by simpa using hs)]
        simp [nodeBytes, hk]
      have hi1 : chainIndex.val = i.val := by
        rw [hChainIndex, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        simp [UScalarTy.numBits]; omega
      have hin : chainIndex' = chainIndex := hChainIndex'.trans hChainIndex.symm
      rw [hsrc', hvalue, hinput, hx, hin, hi1]
      rfl
    have hnew : (abytes (put copied)).take (i'.val * n.val) =
        (List.range i'.val).flatMap (wotsEndpoint (bvals skSeed) (bvals pkSeed) base.spec keyPair.val) := by
      have hp' := copy_into _ _ _ _ off.val hDst hc
      have hlen' : (bvals src).length = n.val := by rw [bvals_length, hSrcLen]
      have ht : i'.val * n.val = off.val + (bvals src).length := by
        rw [hi', Nat.add_mul, Nat.one_mul, hOff, hlen']
      rw [hPut, abytes_from_slice _ _ hp'.2, hp'.1, ht, take_after_copy _ _ _
        (by rw [abytes_length, hlen', hOff]; exact hcap), hOff, hp, hi',
        List.range_succ, List.flatMap_append]
      simp [hbytes]
    have hdec : len.val - i'.val < len.val - i.val := by omega
    exact wots_pk_gen_loop_spec skSeed pkSeed base keyPair n len (put copied) i' hn hk hlen
      (by omega) hnew
  · have he : i.val = len.val := by scalar_tac
    simpa only [WP.spec_ok, he] using hp
termination_by len.val - i.val
decreasing_by assumption

/-- WOTS+ key generation (Algorithm 6) produces the FIPS 205 public key. -/
@[step] theorem wots_pk_gen_spec (p : Params) (skSeed pkSeed : Slice U8)
    (base : TreeAddress) (keyPair : U32) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val) :
    wots_pk_gen p skSeed pkSeed base keyPair ⦃ out => nodeBytes p.n.val out =
      Fips205.wotsPkGen ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩
        (bvals skSeed) (bvals pkSeed) base.spec keyPair.val ⦄ := by
  unfold wots_pk_gen
  step as ⟨len, hl⟩
  have hmax : len.val ≤ 67 := by omega
  have hmul : len.val * p.n.val ≤ 2144 := Nat.mul_le_mul hmax hn
  step with wots_pk_gen_loop_spec skSeed pkSeed base keyPair p.n len _ 0#usize hn hk hmax
    (by simp) (by simp) as ⟨ends, hEnds⟩
  step as ⟨adrs, hAdrs⟩
  step as ⟨size, hSize⟩
  step as ⟨s, hs, _⟩
  step as ⟨out, hOut⟩
  rw [← hk, hOut, hAdrs, array_prefix_bytes ends s _ (by simpa using hs), hSize, hEnds, hl]
  simp [Fips205.wotsPkGen, Fips205.Params.len, WOTS_PK, ← hk]
  rfl

private theorem tree_children (index height height' : U32) (h : 0 < height.val)
    (hh : height.val ≤ 31) (hh' : height'.val = height.val - 1)
    (hi : index.val < 2^(32 - height.val)) :
    2 * index.val + 1 < 2^(32 - height'.val) ∧ 2 * index.val + 1 < 2^32 := by
  have eq : 32 - height'.val = 32 - height.val + 1 := by omega
  have hleft : 2 * index.val + 1 < 2^(32 - height'.val) := by
    rw [eq, pow_succ]; omega
  exact ⟨hleft, lt_of_lt_of_le hleft (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- Algorithm 9 for every subtree whose leaf addresses fit in 32 bits. -/
@[step] theorem xmss_node_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (index height : U32) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val)
    (hh : height.val ≤ 31) (hi : index.val < 2^(32-height.val)) :
    xmss_node p skSeed pkSeed base index height ⦃ out => nodeBytes p.n.val out =
      Fips205.xmssNode ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩
        (bvals skSeed) (bvals pkSeed) base.spec index.val height.val ⦄ := by
  unfold xmss_node
  split
  · rename_i h
    rw [h]
    exact wots_pk_gen_spec p skSeed pkSeed base index hn hk
  · rename_i h
    have hp : 0 < height.val := by scalar_tac
    have hlim : 2 ^ (32 - height.val) ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpk : pkSeed.length ≤ 32 := hk ▸ hn
    step as ⟨leftIndex, hLeftIndex⟩
    step as ⟨height', hHeight'⟩
    have hdec : height'.val < height.val := by rw [hHeight']; scalar_tac
    have hchildren := tree_children index height height' hp hh hHeight' hi
    step with xmss_node_spec p skSeed pkSeed base leftIndex height' hn hk (by omega)
      (by rw [hLeftIndex]; omega) as ⟨left, hLeft⟩
    step as ⟨rightIndex, hRightIndex⟩
    step with xmss_node_spec p skSeed pkSeed base rightIndex height' hn hk (by omega)
      (by rw [hRightIndex, hLeftIndex]; exact hchildren.1) as ⟨right, hRight⟩
    step as ⟨adrs, hAdrs⟩
    step as ⟨s, hs, _⟩
    step as ⟨t, ht, _⟩
    step as ⟨out, hOut⟩
    rw [← hk, hOut, hAdrs, array_prefix_bytes left s _ (by simpa using hs),
      array_prefix_bytes right t _ (by simpa using ht)]
    change Fips205.hash _ _ (nodeBytes p.n.val left ++ nodeBytes p.n.val right) = _
    rw [hLeft, hRight, hRightIndex, hLeftIndex, ← hk,
      show height.val = height'.val + 1 by omega, Fips205.xmssNode]
    simp [TREE]
termination_by height.val
decreasing_by all_goals assumption

/-- Algorithm 15 with 32-bit leaf addresses. -/
@[step] theorem fors_node_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair index height : U32) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val)
    (hh : height.val ≤ 31) (hi : index.val < 2^(32-height.val)) :
    fors_node p skSeed pkSeed base keyPair index height ⦃ out => nodeBytes p.n.val out =
      Fips205.forsNode ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩
        (bvals skSeed) (bvals pkSeed) base.spec keyPair.val index.val height.val ⦄ := by
  unfold fors_node
  have hpk : pkSeed.length ≤ 32 := hk ▸ hn
  step as ⟨adrs, hAdrs⟩
  split
  · rename_i h
    have hz : height.val = 0 := by scalar_tac
    step as ⟨sk, hs⟩
    step as ⟨src, hSrc, _⟩
    step as ⟨out, hOut⟩
    step
    step
    rw [← hk, hOut, array_prefix_bytes sk src _ (by simpa using hSrc)]
    change Fips205.hash _ _ (nodeBytes p.n.val sk) = _
    rw [← hk, hs, hAdrs, hz, Fips205.forsNode]
    simp [FORS_TREE]
  · rename_i h
    have hp : 0 < height.val := by scalar_tac
    have hlim : 2 ^ (32 - height.val) ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
    step as ⟨leftIndex, hLeftIndex⟩
    step as ⟨height', hHeight'⟩
    have hdec : height'.val < height.val := by rw [hHeight']; scalar_tac
    have hchildren := tree_children index height height' hp hh hHeight' hi
    step with fors_node_spec p skSeed pkSeed base keyPair leftIndex height' hn hk (by omega)
      (by rw [hLeftIndex]; omega) as ⟨left, hLeft⟩
    step as ⟨rightIndex, hRightIndex⟩
    step with fors_node_spec p skSeed pkSeed base keyPair rightIndex height' hn hk (by omega)
      (by rw [hRightIndex, hLeftIndex]; exact hchildren.1) as ⟨right, hRight⟩
    step as ⟨s, hs, _⟩
    step as ⟨t, ht, _⟩
    step as ⟨out, hOut⟩
    rw [← hk, hOut, hAdrs, array_prefix_bytes left s _ (by simpa using hs),
      array_prefix_bytes right t _ (by simpa using ht)]
    change Fips205.hash _ _ (nodeBytes p.n.val left ++ nodeBytes p.n.val right) = _
    rw [hLeft, hRight, hRightIndex, hLeftIndex, ← hk,
      show height.val = height'.val + 1 by omega, Fips205.forsNode]
    simp [FORS_TREE]
termination_by height.val
decreasing_by all_goals assumption

end qum.slhdsa.tree
