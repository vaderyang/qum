import QumProofs.SlhdsaTree

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length)

namespace qum.slhdsa.tree

private theorem auth_parent_spec (pkSeed : Slice U8) (address : Array U8 32#usize)
    (node : Array U8 32#usize) (sibling : Slice U8) (n : Usize) (parity : U32)
    (hn : n.val ≤ 32) (hk : pkSeed.length = n.val) (hs : sibling.length = n.val) :
    (if parity = 0#u32 then do
      let child ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ node.to_slice
      hash_pair pkSeed address child sibling
    else do
      let child ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ node.to_slice
      hash_pair pkSeed address sibling child) ⦃ out =>
      nodeBytes n.val out = Fips205.hash (bvals pkSeed) (abytes address)
        (if parity.val = 0 then nodeBytes n.val node ++ bvals sibling
          else bvals sibling ++ nodeBytes n.val node) ⦄ := by
  have hpk : pkSeed.length ≤ 32 := hk ▸ hn
  split
  · rename_i h
    step as ⟨s, hS, _⟩
    step as ⟨out, hOut⟩
    rw [h, ← hk, hOut, array_prefix_bytes node s _ (by simpa using hS)]
    simp [nodeBytes, hk]
  · rename_i h
    have hp : parity.val ≠ 0 := by scalar_tac
    step as ⟨s, hS, _⟩
    step as ⟨out, hOut⟩
    rw [ite_eq_right hp, ← hk, hOut, array_prefix_bytes node s _ (by simpa using hS)]
    simp [nodeBytes, hk]

private theorem auth_root_loop_spec (pkSeed : Slice U8) (base : TreeAddress) (kind keyPair idx : U32)
    (node : Array U8 32#usize) (auth : Slice U8) (n pos : Usize) (height : U32) (remaining : Nat)
    (hn : n.val ≤ 32) (hpos : 0 < n.val) (hk : pkSeed.length = n.val)
    (hl : pos.val + remaining*n.val = auth.length) (hh : height.val + remaining < 2^32) :
    auth_root_loop pkSeed base kind keyPair idx node auth n pos height ⦃ out =>
      nodeBytes n.val out = Fips205.authRoot (bvals pkSeed) base.spec kind.val keyPair.val height.val
        idx.val (nodeBytes n.val node) ((bvals auth).drop pos.val) remaining ⦄ := by
  unfold auth_root_loop
  dsimp only
  cases remaining with
  | zero =>
    have he : ¬pos < auth.len := by scalar_tac
    simp [he, WP.spec_ok, Fips205.authRoot]
  | succ remaining =>
    rw [Nat.succ_mul] at hl
    have he : pos < auth.len := by scalar_tac
    rw [ite_eq_left he]
    step as ⟨parent, hParent, _⟩
    step as ⟨adrs, hAdrs⟩
    step as ⟨pos', hPos'⟩
    step as ⟨sibling, hSibling, hSibLen⟩
    step as ⟨parity, hParity⟩
    have hLen : sibling.length = n.val := by rw [hSibLen, hPos']; omega
    step with auth_parent_spec pkSeed adrs node sibling n parity hn hk hLen as ⟨next, hNext⟩
    step as ⟨height', hHeight'⟩
    have hl' : pos'.val + remaining*n.val = auth.length := by omega
    have hh' : height'.val + remaining < 2^32 := by scalar_tac
    step with auth_root_loop_spec pkSeed base kind keyPair parent next auth n pos' height'
      remaining hn hpos hk hl' hh' as ⟨out, hOut⟩
    have hSiblingBytes : bvals sibling = ((bvals auth).drop pos.val).take pkSeed.length := by
      rw [slice_bytes auth sibling _ _ hSibling, Fips205.chunk, hPos', hk]
      simp
    have hd : (bvals auth).drop pos'.val = ((bvals auth).drop pos.val).drop pkSeed.length := by
      rw [hPos', hk, List.drop_drop]
    have hParent' : parent.val = idx.val / 2 := by
      rw [hParent, Nat.shiftRight_eq_div_pow]
    rw [hOut, hNext, hAdrs, hSiblingBytes, hd, hParent', hHeight', hParity,
      Fips205.authRoot, bvals_length]
    simp
termination_by remaining

/-- Recover the root from the authentication elements in their wire order.
    This is the shared path evaluation in Algorithms 11 and 17. -/
@[step] theorem auth_root_spec (pkSeed : Slice U8) (base : TreeAddress) (kind keyPair idx : U32)
    (node : Array U8 32#usize) (auth : Slice U8) (levels : Nat)
    (hn : pkSeed.length ≤ 32) (hpos : 0 < pkSeed.length)
    (hl : auth.length = levels * pkSeed.length) (hh : levels < 2^32-1) :
    auth_root pkSeed base kind keyPair idx node auth ⦃ out =>
      nodeBytes pkSeed.length out = Fips205.authRoot (bvals pkSeed) base.spec kind.val keyPair.val 1
        idx.val (nodeBytes pkSeed.length node) (bvals auth) levels ⦄ := by
  unfold auth_root
  simpa using auth_root_loop_spec pkSeed base kind keyPair idx node auth pkSeed.len
    0#usize 1#u32 levels hn hpos rfl (by simpa using hl.symm) (by change 1 + levels < 2^32; omega)

end qum.slhdsa.tree
