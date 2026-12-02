import QumProofs.Codec
open Aeneas Aeneas.Std Result

/-!
# Sampling (src/sampling.rs) against FIPS 203 §4.2.2
-/

namespace qum

open ntt (toPoly Wf)

/-- Bit k of BytesToBits(B) is `decBit B k`. -/
theorem bytesToBits_get (B : List Nat) (k : Nat) (hk : k < 8 * B.length) :
    (Spec.bytesToBits B)[k]! = decBit B k := by
  unfold Spec.bytesToBits decBit
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem bvals_length (s : Slice U8) : (bvals s).length = s.length := by simp [bvals]

/-! ## Algorithm 8: SamplePolyCBD -/

@[step]
theorem bit_spec (buf : Slice U8) (k : Usize) (hk : k.val < 8 * buf.length) :
    sampling.bit buf k ⦃ r => r.val = decBit (bvals buf) k.val ∧ r.val ≤ 1 ⦄ := by
  unfold sampling.bit
  have hkb : k.val / 8 < buf.val.length := by
    have : buf.length = buf.val.length := rfl
    omega
  step*
  · have hlt : i3.val &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
    simp only [U8.cast_U32_val_eq, i4_post, UScalar.val_and]
    rw [show (1#u8).val = 1 from rfl, Nat.and_one_is_mod, i3_post, Nat.shiftRight_eq_div_pow,
      i1_post, i2_post]
    unfold decBit
    rw [bvals_get buf _ hkb]
    simp only [i_post]
    constructor <;> first | trivial | rfl | omega

/-- The two sums of Algorithm 8, line 4–5, for coefficient i. -/
def cbdX (eta : Nat) (B : List Nat) (i n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, decBit B (2 * i * eta + j)

def cbdY (eta : Nat) (B : List Nat) (i n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, decBit B (2 * i * eta + eta + j)

theorem decBit_le (B : List Nat) (k : Nat) : decBit B k ≤ 1 := by
  unfold decBit; omega

theorem cbdX_le (eta : Nat) (B : List Nat) (i n : Nat) : cbdX eta B i n ≤ n := by
  unfold cbdX
  calc _ ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ => decBit_le _ _
    _ = n := by simp

theorem cbdY_le (eta : Nat) (B : List Nat) (i n : Nat) : cbdY eta B i n ≤ n := by
  unfold cbdY
  calc _ ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ => decBit_le _ _
    _ = n := by simp

/-- Inner loop of `cbd`: accumulate x and y for coefficient i from bit j on. -/
@[step]
theorem cbd_inner_spec (eta : Usize) (buf : Slice U8) (i : Usize) (x y : U32) (j : Usize)
    (heta : eta.val ≤ 3) (hlen : buf.length = 64 * eta.val) (hi : i.val < 256)
    (hj : j.val ≤ eta.val) (hx : x.val = cbdX eta.val (bvals buf) i.val j.val)
    (hy : y.val = cbdY eta.val (bvals buf) i.val j.val) :
    sampling.cbd_loop0_loop0 eta buf i x y j ⦃ x' y' =>
      x'.val = cbdX eta.val (bvals buf) i.val eta.val ∧
      y'.val = cbdY eta.val (bvals buf) i.val eta.val ⦄ := by
  unfold sampling.cbd_loop0_loop0
  split
  · rename_i hlt
    have hje : j.val < eta.val := by scalar_tac
    -- every bit index of coefficient i is below 2(i+1)·eta ≤ 512·eta = 8·len
    have hblk : 2 * i.val * eta.val + eta.val + eta.val ≤ 8 * buf.length := by
      have := Nat.mul_le_mul_right eta.val (show 2 * i.val + 2 ≤ 512 by omega)
      rw [hlen]; nlinarith
    have hxb := cbdX_le eta.val (bvals buf) i.val j.val
    have hyb := cbdY_le eta.val (bvals buf) i.val j.val
    step*
    case hx =>
      rw [x1_post, hx, i4_post, i3_post, i2_post, i1_post, j1_post]
      unfold cbdX; rw [Finset.sum_range_succ]
    case hy =>
      rw [y1_post, hy, i8_post, i7_post, i6_post, i5_post, i1_post, j1_post]
      unfold cbdY; rw [Finset.sum_range_succ]
    -- index arithmetic: all indices are below 2(i+1)·eta ≤ 8·len
    all_goals try (
      simp only [*]
      generalize 2 * i.val * eta.val = P at hblk ⊢
      scalar_tac)
  · rename_i hge
    simp only [WP.spec_ok, WP.uncurry'_pair]
    have : j.val = eta.val := by scalar_tac
    rw [hx, hy, this]
    exact ⟨rfl, rfl⟩
termination_by eta.val - j.val
decreasing_by scalar_decr_tac

/-- Coefficient i of SamplePolyCBD_η(B) (Algorithm 8, line 6). -/
def cbdCoeff (eta : Nat) (B : List Nat) (i : Nat) : ZMod 3329 :=
  (cbdX eta B i eta : ZMod 3329) - (cbdY eta B i eta : ZMod 3329)

/-- Outer loop of `cbd` from coefficient i on. -/
theorem cbd_outer_spec (eta : Usize) (buf : Slice U8) (f : Array U16 256#usize) (i : Usize)
    (heta : eta.val ≤ 3) (hlen : buf.length = 64 * eta.val) (hi : i.val ≤ 256)
    (hf : ∀ i' < i.val, (f.val[i']!).val < 3329 ∧
      ((f.val[i']!).val : ZMod 3329) = cbdCoeff eta.val (bvals buf) i') :
    sampling.cbd_loop0 eta buf f i ⦃ f' =>
      ∀ i' < 256, (f'.val[i']!).val < 3329 ∧
        ((f'.val[i']!).val : ZMod 3329) = cbdCoeff eta.val (bvals buf) i' ⦄ := by
  unfold sampling.cbd_loop0
  split
  · rename_i hlt
    simp only [ntt.N] at hlt
    have hi' : i.val < 256 := by scalar_tac
    have hQ : ntt.Q.val = 3329 := by simp [ntt.Q]
    have hxb := cbdX_le eta.val (bvals buf) i.val eta.val
    have hyb := cbdY_le eta.val (bvals buf) i.val eta.val
    step*
    case hx => simp [cbdX]
    case hy => simp [cbdY]
    case hf =>
      intro i' hi4
      rw [a_post, Aeneas.Std.Array.set_val_eq, getElem!_set']
      by_cases e : i' = i.val
      · rw [if_pos ⟨e, by rw [ntt.length_val]; exact hi'⟩, e, i3_post]
        refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
        rw [ZMod.natCast_mod, i2_post, Nat.cast_sub i2_post1, i1_post, hQ, x_post, x_post1]
        unfold cbdCoeff
        push_cast
        ring
      · rw [if_neg (by tauto)]
        exact hf i' (by rw [i4_post] at hi4; omega)
  · rename_i hge
    simp only [ntt.N] at hge
    simp only [WP.spec_ok]
    intro i' hi'
    exact hf i' (by scalar_tac)
termination_by 256 - i.val
decreasing_by scalar_decr_tac

/-- **SamplePolyCBD_η.** For 1 ≤ η ≤ 3 and 64·η input bytes, the Rust `cbd`
    succeeds, returns canonical coefficients, and equals FIPS 203 Algorithm 8. -/
@[step]
theorem cbd_spec (eta : Usize) (buf : Slice U8) (heta1 : 1 ≤ eta.val) (heta : eta.val ≤ 3)
    (hlen : buf.length = 64 * eta.val) :
    sampling.cbd eta buf ⦃ f => Wf f ∧ toPoly f = Spec.samplePolyCBD eta.val (bvals buf) ⦄ := by
  unfold sampling.cbd
  step*
  step with cbd_outer_spec eta buf _ 0#usize heta hlen (by simp) (by simp) as ⟨f, hf⟩
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := (hf i (by rwa [ntt.length_val] at hi)).1
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  · apply List.ext_getElem (by simp [ntt.toPoly, ntt.length_val, Spec.samplePolyCBD])
    intro i h1 h2
    have hi : i < 256 := by simpa [ntt.toPoly, ntt.length_val] using h1
    have e := (hf i hi).2
    rw [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [ntt.length_val]; exact hi)] at e
    simp only [Option.getD_some] at e
    simp only [ntt.toPoly, List.getElem_map, e, Spec.samplePolyCBD, List.getElem_range,
      cbdCoeff, cbdX, cbdY]
    have hB : (bvals buf).length = 64 * eta.val := by rw [bvals_length]; exact hlen
    have hbnd : 2 * i * eta.val + eta.val + eta.val ≤ 8 * (bvals buf).length := by
      have := Nat.mul_le_mul_right eta.val (show 2 * i + 2 ≤ 512 by omega)
      rw [hB]; nlinarith
    congr 1
    · push_cast
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [bytesToBits_get _ _ (by omega)]
    · push_cast
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [bytesToBits_get _ _ (by omega)]

/-! ## Algorithm 7: SampleNTT (rejection sampling) -/

/-- The k-th 3-byte group of B. -/
def tripleAt (B : List Nat) (k : Nat) : Nat × Nat × Nat := (B[3 * k]!, B[3 * k + 1]!, B[3 * k + 2]!)

/-- The coefficients accepted so far: the first n entries of a. -/
def accepted (a : Array U16 256#usize) (n : Nat) : List Nat := (a.val.take n).map (·.val)

theorem accepted_length (a : Array U16 256#usize) (n : Nat) (hn : n ≤ 256) :
    (accepted a n).length = n := by
  simp [accepted, ntt.length_val]; omega

/-- Writing d at position n appends d to the accepted prefix. -/
theorem accepted_set (a : Array U16 256#usize) (n : Usize) (d : U16) (hn : n.val < 256) :
    accepted (a.set n d) (n.val + 1) = accepted a n.val ++ [d.val] := by
  unfold accepted
  have hl : n.val < a.val.length := by rw [ntt.length_val]; exact hn
  rw [Aeneas.Std.Array.set_val_eq,
    List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hl),
    List.take_set_of_le (le_refl _), List.getElem_set_self, List.map_append]
  rfl

/-- `sampleStep` as Rust computes it: two guarded appends. -/
theorem sampleStep_eq (acc : List Nat) (c0 c1 c2 : Nat) :
    Spec.sampleStep acc (c0, c1, c2) =
      let d1 := c0 + 256 * (c1 % 16)
      let d2 := c1 / 16 + 16 * c2
      let acc1 := if d1 < 3329 ∧ acc.length < 256 then acc ++ [d1] else acc
      if d2 < 3329 ∧ acc1.length < 256 then acc1 ++ [d2] else acc1 := by
  unfold Spec.sampleStep
  simp only [Spec.q]
  split_ifs <;> simp_all <;> omega

/-- One guarded append, as the Rust code does it. -/
theorem guarded_append_spec (a : Array U16 256#usize) (n : Usize) (d : U16) (dq : U32)
    (hdq : dq.val = d.val) (hn : n.val ≤ 256) :
    (if dq < ntt.Q then
      if n < ntt.N then do
        let a2 ← a.update n d
        let n2 ← n + 1#usize
        ok (a2, n2)
      else ok (a, n)
    else ok (a, n)) ⦃ a' n' =>
      n'.val ≤ 256 ∧ accepted a' n'.val =
        (if d.val < 3329 ∧ (accepted a n.val).length < 256 then accepted a n.val ++ [d.val]
         else accepted a n.val) ⦄ := by
  have hQ : ntt.Q.val = 3329 := by simp [ntt.Q]
  rw [accepted_length a n.val hn]
  split
  · rename_i hq
    have hq' : d.val < 3329 := by rw [← hdq, ← hQ]; exact hq
    split
    · rename_i hN
      have hN' : n.val < 256 := by simp only [ntt.N] at hN; scalar_tac
      step*
      refine ⟨by omega, ?_⟩
      rw [n2_post, a2_post, accepted_set a n d hN', if_pos ⟨hq', hN'⟩]
    · rename_i hN
      have hN' : ¬ n.val < 256 := by simp only [ntt.N] at hN; scalar_tac
      simp only [WP.spec_ok, WP.uncurry'_pair]
      exact ⟨hn, by rw [if_neg (by tauto)]⟩
  · rename_i hq
    have hq' : ¬ d.val < 3329 := by rw [← hdq, ← hQ]; scalar_tac
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨hn, by rw [if_neg (by tauto)]⟩

theorem rej_sample_loop_spec (a : Array U16 256#usize) (n : Usize) (block : Slice U8)
    (k : Usize) (m : Nat) (hn : n.val ≤ 256) (hk : k.val = 3 * m)
    (hm : m ≤ block.length / 3) (hsmall : block.length < 2 ^ 16) :
    sampling.rej_sample_loop a n block k ⦃ n' a' =>
      n'.val ≤ 256 ∧ accepted a' n'.val =
        ((List.range' m (block.length / 3 - m)).map (tripleAt (bvals block))).foldl
          Spec.sampleStep (accepted a n.val) ⦄ := by
  unfold sampling.rej_sample_loop
  have hbl : block.length = block.val.length := rfl
  have hk3 : k.val + 3 ≤ Usize.max := by scalar_tac
  step as ⟨i, hi⟩
  split
  · rename_i hle
    have hm1 : m < block.length / 3 := by
      have : i.val ≤ block.val.length := by scalar_tac
      omega
    have hb : 3 * m + 2 < block.val.length := by
      have : block.length = block.val.length := rfl
      omega
    have hQ : ntt.Q.val = 3329 := by simp [ntt.Q]
    step*
    -- the three bytes and the two 12-bit candidates
    have hk0 : 3 * m < block.val.length := by omega
    have hc0 : c0.val = (bvals block)[3 * m]! := by
      rw [c0_post, U8.cast_U16_val_eq, i2_post, bvals_get _ _ hk0]; simp only [hk]
    have hc1 : c1.val = (bvals block)[3 * m + 1]! := by
      rw [c1_post, U8.cast_U16_val_eq, i4_post, bvals_get _ _ (by omega)]; simp only [i3_post, hk]
    have hc2 : c2.val = (bvals block)[3 * m + 2]! := by
      rw [c2_post, U8.cast_U16_val_eq, i6_post, bvals_get _ _ (by omega)]; simp only [i5_post, hk]
    have hb0 : c0.val < 256 := by rw [c0_post, U8.cast_U16_val_eq]; exact i2.hBounds
    have hb1 : c1.val < 256 := by rw [c1_post, U8.cast_U16_val_eq]; exact i4.hBounds
    have hb2 : c2.val < 256 := by rw [c2_post, U8.cast_U16_val_eq]; exact i6.hBounds
    have h7 : i7.val = c1.val % 16 := by
      rw [i7_post, UScalar.val_and, show (15#u16).val = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hd1 : d1.val = c0.val + 256 * (c1.val % 16) := by
      have h8 : i8.val = i7.val * 2 ^ 8 := by
        rw [i8_post, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp [U16.size, U16.numBits, UScalarTy.numBits]; omega)
      rw [d1_post, UScalar.val_or, h8, ← Nat.shiftLeft_eq, or_shift_eq_add _ _ _ (by omega), h7]
      ring
    have hd2 : d2.val = c1.val / 16 + 16 * c2.val := by
      have h9 : i9.val = c1.val / 2 ^ 4 := by rw [i9_post, Nat.shiftRight_eq_div_pow]
      have h10 : i10.val = c2.val * 2 ^ 4 := by
        rw [i10_post, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp [U16.size, U16.numBits, UScalarTy.numBits]; omega)
      rw [d2_post, UScalar.val_or, h10, ← Nat.shiftLeft_eq, or_shift_eq_add _ _ _ (by
        rw [h9]; exact Nat.div_lt_of_lt_mul (by omega)), h9]
      ring
    step with guarded_append_spec a n d1 i11 (by rw [i11_post, U16.cast_U32_val_eq]) hn
      as ⟨a1, n1, hn1, ha1⟩
    step as ⟨i12, hi12⟩
    step with guarded_append_spec a1 n1 d2 i12 (by rw [hi12, U16.cast_U32_val_eq]) hn1
      as ⟨a2, n2, hn2, ha2⟩
    step with rej_sample_loop_spec a2 n2 block i (m + 1) hn2 (by rw [hi, hk]; ring)
      (by omega) hsmall as ⟨n', a', hn', ha'⟩
    refine ⟨hn', ?_⟩
    rw [ha', show block.length / 3 - m = (block.length / 3 - (m + 1)) + 1 by omega,
      List.range'_succ, List.map_cons, List.foldl_cons]
    congr 1
    rw [ha2, ha1]
    unfold tripleAt
    rw [sampleStep_eq, ← hc0, ← hc1, ← hc2]
    dsimp only
    rw [← hd1, ← hd2]
  · rename_i hgt
    simp only [WP.spec_ok, WP.uncurry'_pair]
    have : block.length / 3 - m = 0 := by
      have : block.val.length < i.val := by scalar_tac
      omega
    rw [this]
    exact ⟨hn, rfl⟩
termination_by block.length - k.val
decreasing_by scalar_decr_tac

/-- **Rejection sampling on one XOF block.** Given n ≤ 256 accepted coefficients in
    `a`, the Rust `rej_sample` processes every 3-byte group of the block exactly as
    Algorithm 7 (lines 5–13) does: the accepted list grows by `Spec.sampleStep`
    over the block's groups. -/
@[step]
theorem rej_sample_spec (a : Array U16 256#usize) (n : Usize) (block : Slice U8)
    (hn : n.val ≤ 256) (hsmall : block.length < 2 ^ 16) :
    sampling.rej_sample a n block ⦃ n' a' =>
      n'.val ≤ 256 ∧
      accepted a' n'.val = (Spec.triples (bvals block)).foldl Spec.sampleStep (accepted a n.val) ⦄ := by
  unfold sampling.rej_sample
  step with rej_sample_loop_spec a n block 0#usize 0 hn (by simp) (by omega) hsmall
    as ⟨n', a', hn', ha'⟩
  refine ⟨hn', ?_⟩
  rw [ha', Spec.triples, bvals_length, List.range_eq_range']
  rfl

/-! ## Reading the XOF in blocks is the same as reading it 3 bytes at a time -/

theorem getElem!_append_left' (l1 l2 : List Nat) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_right' (l1 l2 : List Nat) (i : Nat) (h : l1.length ≤ i) :
    (l1 ++ l2)[i]! = l2[i - l1.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

/-- The 3-byte groups of a concatenation are the groups of each part, when the
    first part is a whole number of groups (e.g. a 168-byte SHAKE128 block). -/
theorem triples_append (B1 B2 : List Nat) (h : B1.length % 3 = 0) :
    Spec.triples (B1 ++ B2) = Spec.triples B1 ++ Spec.triples B2 := by
  unfold Spec.triples
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_map,
    List.length_range]
  split
  · rename_i hk
    rw [getElem!_append_left' _ _ _ (by omega), getElem!_append_left' _ _ _ (by omega),
      getElem!_append_left' _ _ _ (by omega)]
  · rename_i hk
    have e : ∀ t < 3, 3 * k + t - B1.length = 3 * (k - B1.length / 3) + t := fun t _ => by omega
    rw [getElem!_append_right' _ _ _ (by omega), getElem!_append_right' _ _ _ (by omega),
      getElem!_append_right' _ _ _ (by omega), show 3 * k - B1.length = 3 * (k - B1.length / 3) by
        omega, e 1 (by norm_num), e 2 (by norm_num)]

/-- **SampleNTT over a sequence of XOF blocks.** Running the per-block rejection
    sampling on consecutive blocks (each a whole number of 3-byte groups) gives
    Algorithm 7 on the concatenated XOF output. This is exactly what the Rust
    `sample_ntt` loop does with `rej_sample` on successive 168-byte blocks. -/
theorem sampleNTT_blocks (bs : List (List Nat)) (h : ∀ b ∈ bs, b.length % 3 = 0) :
    Spec.sampleNTT bs.flatten = bs.foldl (fun acc b => (Spec.triples b).foldl Spec.sampleStep acc) [] := by
  unfold Spec.sampleNTT
  suffices ∀ acc, (Spec.triples bs.flatten).foldl Spec.sampleStep acc =
      bs.foldl (fun acc b => (Spec.triples b).foldl Spec.sampleStep acc) acc from this []
  induction bs with
  | nil => intro acc; simp [Spec.triples]
  | cons b bs ih =>
    intro acc
    rw [List.flatten_cons, triples_append _ _ (h b (by simp)), List.foldl_append, List.foldl_cons,
      ih (fun b' hb' => h b' (by simp [hb']))]

end qum
