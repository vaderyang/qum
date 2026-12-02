import QumProofs.Fips205
import QumProofs.MldsaShakeParts

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length abytes_length bvals_to_slice abytes_from_slice
  copy_into map_setSlice setSlice_eq)

namespace Fips205

theorem shake256_short (input : Bytes) (n : Nat) (hn : n ≤ 136) :
    Fips202.shake256 input n = Fips202.rateBytes (Fips202.absorb 136 31 input) n := by
  rw [Fips202.shake256, qum.keccak.spec_sponge_fold]
  by_cases h : n = 0
  · subst n; rfl
  · rw [show (n + 136 - 1) / 136 = 1 by omega]
    simp [qum.keccak.squeezeStep, Nat.min_eq_right hn]

theorem shake256_take (input : Bytes) (n m : Nat) (hn : n ≤ m) (hm : m ≤ 136) :
    (Fips202.shake256 input m).take n = Fips202.shake256 input n := by
  rw [shake256_short _ m hm, shake256_short _ n (by omega)]
  simp [Fips202.rateBytes, ← List.map_take, Nat.min_eq_left hn]

theorem hash_length (pkSeed adrs input : Bytes) (hn : pkSeed.length ≤ 136) :
    (hash pkSeed adrs input).length = pkSeed.length := by
  simp [hash, shake256_short _ _ hn, Fips202.rateBytes]

theorem chain_length (pkSeed : Bytes) (base : TreeAddress) (keyPair index start : Nat)
    (value : Bytes) (steps : Nat) (hl : value.length = pkSeed.length) (hn : pkSeed.length ≤ 136) :
    (chain pkSeed base keyPair index start value steps).length = pkSeed.length := by
  induction steps generalizing start value with
  | zero => exact hl
  | succ steps ih => exact ih _ _ (hash_length _ _ _ hn)

end Fips205

namespace qum.slhdsa

def ParameterSet.toFips205 : ParameterSet → Fips205.ParameterSet
  | .Shake128s => .shake128s
  | .Shake128f => .shake128f
  | .Shake192s => .shake192s
  | .Shake192f => .shake192f
  | .Shake256s => .shake256s
  | .Shake256f => .shake256f

def Params.Matches (p : Params) (s : Fips205.Params) : Prop :=
  p.n.val = s.n ∧ p.d.val = s.d ∧ p.h_prime.val = s.hPrime ∧ p.a.val = s.a ∧ p.k.val = s.k

@[step] theorem params_spec (set : ParameterSet) :
    set.params ⦃ p => p.Matches set.toFips205.params ⦄ := by
  cases set <;> simp [ParameterSet.params, Params.Matches, ParameterSet.toFips205,
    Fips205.ParameterSet.params, WP.spec_ok]

theorem parameters_bounds (set : Fips205.ParameterSet) :
    let p := set.params
    (0 < p.n ∧ p.n ≤ 32) ∧ (0 < p.d ∧ p.d ≤ 22) ∧ p.hPrime ≤ 9 ∧ p.a ≤ 14 ∧
      p.k ≤ 35 ∧ p.treeBits ≤ 64 ∧ p.digestLen ≤ 64 := by
  cases set <;> decide

@[step] theorem wots_len_spec (p : Params) (h : p.n.val ≤ 32) :
    p.wots_len ⦃ out => out.val = 2 * p.n.val + 3 ⦄ := by
  unfold Params.wots_len
  step*

def tree.TreeAddress.spec (base : tree.TreeAddress) : Fips205.TreeAddress :=
  ⟨base.layer.val, base.tree.val⟩

theorem slice_bytes (s sub : Slice U8) (i j : Nat) (h : sub.val = s.val.slice i j) :
    bvals sub = Fips205.chunk (bvals s) i (j - i) := by
  simp [bvals, h, List.slice, Fips205.chunk, List.map_take, List.map_drop]

theorem array_slice_bytes {n : Usize} (a : Array U8 n) (s : Slice U8) (i j : Nat)
    (h : s.val = a.val.slice i j) :
    bvals s = Fips205.chunk (abytes a) i (j - i) := by
  simp [bvals, abytes, h, List.slice, Fips205.chunk, List.map_take, List.map_drop]

theorem array_prefix_bytes {n : Usize} (a : Array U8 n) (s : Slice U8) (k : Nat)
    (h : s.val = a.val.slice 0 k) : bvals s = (abytes a).take k := by
  simp [bvals, abytes, h, List.slice]

theorem copy_result (a out input : Slice U8) (i : Nat)
    (h : out.val = a.val.setSlice! i input.val) :
    bvals out = (bvals a).setSlice! i (bvals input) := by
  simp [bvals, h]

theorem take_after_copy {α : Type} (buf x : List α) (pos : Nat)
    (h : pos + x.length ≤ buf.length) :
    (buf.setSlice! pos x).take (pos + x.length) = buf.take pos ++ x := by
  rw [setSlice_eq _ _ _ h, List.append_assoc, ← List.append_assoc (buf.take pos),
    List.take_left']
  simp [Nat.min_eq_left (show pos ≤ buf.length by omega)]

namespace tree

def nodeBytes (n : Nat) (node : Array U8 32#usize) : Fips205.Bytes := (abytes node).take n

theorem nodeBytes_length (n : Nat) (node : Array U8 32#usize) (hn : n ≤ 32) :
    (nodeBytes n node).length = n := by
  simp [nodeBytes, abytes_length, Nat.min_eq_left hn]

@[step] theorem word_bytes_spec (word : U32) :
    word_bytes word ⦃ out => abytes out = Fips205.toByte word.val 4 ⦄ := by
  unfold word_bytes
  step*
  simp [abytes, Array.make, Fips205.toByte, List.range_succ, UScalar.cast_val_eq, *]

private theorem wordBytes_tree (tree : U64) :
    [0, 0, 0, 0] ++ Fips205.toByte (tree.val >>> 32) 4 ++
      Fips205.toByte (tree.val % 2^32) 4 = Fips205.toByte tree.val 12 := by
  have hb : tree.val < 2^64 := tree.bv.isLt
  simp [Fips205.toByte, List.range_succ, Nat.shiftRight_eq_div_pow]
  omega

private theorem bytes4 (a : Array U8 4#usize) :
    abytes a = [a.val[0].val, a.val[1].val, a.val[2].val, a.val[3].val] := by
  apply List.ext_getElem (by simp [abytes_length])
  intro i h₁ h₂
  change i < 4 at h₂
  interval_cases i <;> simp [abytes]

@[step] theorem address_spec (base : TreeAddress) (kind keyPair word1 word2 : U32) :
    address base kind keyPair word1 word2 ⦃ out =>
      abytes out = Fips205.address base.spec kind.val keyPair.val word1.val word2.val ⦄ := by
  unfold address
  step*
  have hhi : i1.val = base.tree.val >>> 32 := by
    rw [i1_post, UScalar.cast_val_eq, i_post]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow]
    have hb : base.tree.val < 2^64 := base.tree.bv.isLt
    change base.tree.val / 4294967296 < 4294967296
    omega
  have hlo : i2.val = base.tree.val % 2^32 := by rw [i2_post, UScalar.cast_val_eq]; rfl
  simp only [abytes, Array.make, Array.from_val, List.map_cons, List.map_nil,
    l0_post, l1_post, l2_post, l3_post, th0_post, th1_post, th2_post, th3_post,
    tl0_post, tl1_post, tl2_post, tl3_post, d0_post, d1_post, d2_post, d3_post,
    k0_post, k1_post, k2_post, k3_post, a0_post, a11_post, a21_post, a31_post,
    b0_post, b1_post, b2_post, b3_post]
  change [_ , _, _, _] ++ ([0, 0, 0, 0] ++ [_, _, _, _] ++ [_, _, _, _]) ++
    [_, _, _, _] ++ [_, _, _, _] ++ [_, _, _, _] ++ [_, _, _, _] = _
  rw [← bytes4 a, ← bytes4 a1, ← bytes4 a2, ← bytes4 a3, ← bytes4 a4, ← bytes4 a5, ← bytes4 a6,
    a_post, a1_post, a2_post, a3_post, a4_post, a5_post, a6_post, hhi, hlo, wordBytes_tree]
  rfl

@[step] theorem hash_address_spec (pkSeed : Slice U8) (adrs : Array U8 32#usize)
    (input : Slice U8) (hn : pkSeed.length ≤ 32) :
    hash_address pkSeed adrs input ⦃ out =>
      nodeBytes pkSeed.length out = Fips205.hash (bvals pkSeed) (abytes adrs) (bvals input) ⦄ := by
  unfold hash_address
  step as ⟨addressSlice, hAddress⟩
  step with keccak.shake256_parts_spec as ⟨digest, hdigest⟩
  step*
  have h := copy_into _ _ _ _ 0 s1_post s3_post
  have hlen : s2.length = pkSeed.length := s2_post1
  rw [nodeBytes, to_slice_mut_back_post, abytes_from_slice _ _ h.2, h.1,
    ← hlen, ← bvals_length s2, ← Nat.zero_add (bvals s2).length, take_after_copy]
  · simp only [List.take_zero, List.nil_append]
    rw [array_prefix_bytes digest s2 _ (by simpa using s2_post), hdigest, hAddress,
      bvals_to_slice, Fips205.hash, bvals_length]
    exact Fips205.shake256_take _ pkSeed.length 64 (by omega) (by decide)
  · rw [abytes_length, bvals_length, hlen]
    simpa using hn

@[step] theorem hash_pair_spec (pkSeed : Slice U8) (adrs : Array U8 32#usize)
    (left right : Slice U8) (hn : pkSeed.length ≤ 32)
    (hl : left.length = pkSeed.length) (hr : right.length = pkSeed.length) :
    hash_pair pkSeed adrs left right ⦃ out =>
      nodeBytes pkSeed.length out =
        Fips205.hash (bvals pkSeed) (abytes adrs) (bvals left ++ bvals right) ⦄ := by
  unfold hash_pair
  step*
  have first := copy_into _ _ _ _ 0 s_post s1_post
  have second := copy_into _ _ _ _ pkSeed.length s2_post s3_post
  have hp := array_prefix_bytes (to_slice_mut_back1 s3) s4 i.val (by simpa using s4_post)
  rw [out_post, hp, i_post, to_slice_mut_back1_post,
    abytes_from_slice _ _ second.2, second.1]
  have he : 2 * pkSeed.len.val = pkSeed.length + (bvals right).length := by
    rw [bvals_length, hr]
    change 2 * pkSeed.length = pkSeed.length + pkSeed.length
    omega
  have fit₂ : pkSeed.length + (bvals right).length ≤ (abytes (to_slice_mut_back s1)).length := by
    rw [abytes_length, bvals_length, hr]
    change pkSeed.length + pkSeed.length ≤ 64
    omega
  have fit₁ : 0 + (bvals left).length ≤ (abytes (Array.repeat 64#usize 0#u8)).length := by
    rw [abytes_length, bvals_length, hl, Nat.zero_add]
    change pkSeed.length ≤ 64
    omega
  rw [he, take_after_copy _ _ _ fit₂,
    to_slice_mut_back_post, abytes_from_slice _ _ first.2, first.1,
    ← hl, ← bvals_length left, ← Nat.zero_add (bvals left).length,
    take_after_copy _ _ _ fit₁]
  simp

end tree
end qum.slhdsa
