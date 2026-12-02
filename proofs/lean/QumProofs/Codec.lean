import QumProofs.Arith
import QumProofs.Ntt
import QumProofs.Spec
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

/-!
# Compression and byte encoding (src/codec.rs) against FIPS 203 §4.2.1
-/

namespace qum

/-- ⌊(A + (q−1)/2) / q⌋ = ⌊(2A + q) / 2q⌋: the two ways of rounding half up agree. -/
theorem round_half (A : Nat) : (A + 1664) / 3329 = (2 * A + 3329) / 6658 := by omega

/-- Compress_d, for the widths ML-KEM-768 uses (1 ≤ d ≤ 11) and x < q. -/
@[step]
theorem compress_spec (d : U32) (x : U16) (hd1 : 1 ≤ d.val) (hd : d.val ≤ 11)
    (hx : x.val < 3329) :
    codec.compress d x ⦃ r => r.val = Spec.compress d.val x.val ∧ r.val < 2 ^ d.val ⦄ := by
  unfold codec.compress
  have hQ : ntt.Q.val = 3329 := by simp [ntt.Q]
  have hP : 2 ^ d.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hd
  have hP1 : 2 ^ 1 ≤ 2 ^ d.val := Nat.pow_le_pow_right (by norm_num) hd1
  have hxP : x.val * 2 ^ d.val ≤ 3328 * 2 ^ 11 := Nat.mul_le_mul (by omega) hP
  step*
  simp only [hQ, i_post, Nat.shiftLeft_eq, Nat.one_mul,
    U32.size, U32.numBits, UScalarTy.numBits, UScalar.cast_val_eq] at *
  all_goals try omega
  · -- the mask (1 << d) - 1 turns `&&&` into `% 2^d`
    have hp32 : 2 ^ d.val < 2 ^ 32 := by omega
    have hi5 : i5.val = 2 ^ d.val := by rw [i5_post, Nat.mod_eq_of_lt hp32]
    have hi6 : i6.val = 2 ^ d.val - 1 := by omega
    rw [UScalar.val_and, hi6, Nat.and_two_pow_sub_one_eq_mod] at i7_post
    have hx32 : x.val % 2 ^ 32 = x.val := Nat.mod_eq_of_lt (by omega)
    rw [hx32, Nat.mod_eq_of_lt (by omega)] at i1_post
    have hlt : i7.val < 2 ^ d.val := i7_post ▸ Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt (show i7.val < 2 ^ 16 by omega)]
    refine ⟨?_, hlt⟩
    unfold Spec.compress
    rw [i7_post, i4_post, i3_post, i1_post, i2_post, pow_succ,
      show 2 ^ d.val * 2 * x.val = 2 * (x.val * 2 ^ d.val) by ring, Spec.q,
      show (3329 : Nat) / 2 = 1664 by norm_num, round_half]

/-- Decompress_d, for 1 ≤ d ≤ 11 and y < 2^d; the result is a canonical coefficient. -/
@[step]
theorem decompress_spec (d : U32) (y : U16) (hd1 : 1 ≤ d.val) (hd : d.val ≤ 11)
    (hy : y.val < 2 ^ d.val) :
    codec.decompress d y ⦃ r => r.val = Spec.decompress d.val y.val ∧ r.val < 3329 ⦄ := by
  unfold codec.decompress
  have hQ : ntt.Q.val = 3329 := by simp [ntt.Q]
  have hP : 2 ^ d.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hd
  have hpow : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hyP : y.val * 3329 ≤ 3329 * 2 ^ 11 := by nlinarith
  step*
  simp only [hQ, i_post, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
    U32.size, U32.numBits, UScalarTy.numBits, UScalar.cast_val_eq, U16.cast_U32_val_eq] at *
  have hP' : 2 ^ d.val ≤ 2048 := by simpa using hP
  have hy32 : y.val % 2 ^ 32 = y.val := Nat.mod_eq_of_lt (by omega)
  have hH : 2 ^ i2.val % 2 ^ 32 = 2 ^ (d.val - 1) := by
    rw [i2_post]; exact Nat.mod_eq_of_lt (by omega)
  rw [hy32] at i1_post
  rw [hH] at i3_post
  have hlt : i5.val < 3329 := by
    rw [i5_post, Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  rw [Nat.mod_eq_of_lt (show i5.val < 2 ^ 16 by omega)]
  refine ⟨?_, hlt⟩
  unfold Spec.decompress
  rw [i5_post, i4_post, i1_post, i3_post, Spec.q, pow_succ,
    show 2 * 3329 * y.val + 2 ^ d.val = 2 * (y.val * 3329 + 2 ^ (d.val - 1)) by rw [hpow]; ring,
    show 2 ^ d.val * 2 = 2 * 2 ^ d.val by ring, Nat.mul_div_mul_left _ _ (by norm_num)]

/-! ## Bit arithmetic on natural numbers (bit t of n is n / 2^t % 2) -/

theorem or_shift_eq_add (acc x s : Nat) (h : acc < 2 ^ s) : acc ||| x <<< s = acc + x * 2 ^ s := by
  rw [Nat.lor_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]
  ring

theorem bit_add_low (acc x s t : Nat) (ht : t < s) :
    (acc + x * 2 ^ s) / 2 ^ t % 2 = acc / 2 ^ t % 2 := by
  have e : x * 2 ^ s = 2 ^ t * (2 * (x * 2 ^ (s - t - 1))) := by
    rw [show s = t + (s - t - 1) + 1 by omega, pow_succ, pow_add]
    rw [show t + (s - t - 1) + 1 - t - 1 = s - t - 1 by omega]
    ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem bit_add_high (acc x s t : Nat) (h : acc < 2 ^ s) (ht : s ≤ t) :
    (acc + x * 2 ^ s) / 2 ^ t % 2 = x / 2 ^ (t - s) % 2 := by
  rw [show 2 ^ t = 2 ^ s * 2 ^ (t - s) by rw [← pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul,
    show acc + x * 2 ^ s = acc + 2 ^ s * x by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h, Nat.zero_add]

theorem bit_div (n s t : Nat) : n / 2 ^ s / 2 ^ t % 2 = n / 2 ^ (s + t) % 2 := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- The low m bits of N, reassembled. -/
theorem sum_bits (N m : Nat) : ∑ j ∈ Finset.range m, N / 2 ^ j % 2 * 2 ^ j = N % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]; ring

theorem getElem!_set' {α : Type} [Inhabited α] (l : List α) (i n : Nat) (x : α) :
    (l.set i x)[n]! = if n = i ∧ i < l.length then x else l[n]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = n
  · subst h
    by_cases hi : i < l.length
    · simp [hi]
    · simp [hi, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · simp [h, Ne.symm h]

/-- Byte k of a bit stream b (BitsToBytes, Algorithm 3). -/
def byteOf (b : Nat → Nat) (k : Nat) : Nat := ∑ j ∈ Finset.range 8, b (8 * k + j) * 2 ^ j

/-! ## ByteEncode: the inner loop emits full bytes from the accumulator -/

@[step]
theorem byte_encode_inner_spec (b : Nat → Nat) (out : Slice U8) (acc bits : U32) (o : Usize)
    (hbits : bits.val < 20) (hacc : acc.val < 2 ^ bits.val)
    (hbv : ∀ t < bits.val, acc.val / 2 ^ t % 2 = b (8 * o.val + t))
    (hout : ∀ k < o.val, (out.val[k]!).val = byteOf b k)
    (hlen : 8 * o.val + bits.val ≤ 8 * out.length) :
    codec.byte_encode_loop0_loop0 out acc bits o ⦃ out' acc' bits' o' =>
      bits'.val < 8 ∧ 8 * o'.val + bits'.val = 8 * o.val + bits.val ∧ acc'.val < 2 ^ bits'.val ∧
      (∀ t < bits'.val, acc'.val / 2 ^ t % 2 = b (8 * o'.val + t)) ∧
      (∀ k < o'.val, (out'.val[k]!).val = byteOf b k) ∧ out'.length = out.length ⦄ := by
  unfold codec.byte_encode_loop0_loop0
  split
  · rename_i hge
    have hb8 : 8 ≤ bits.val := by scalar_tac
    step*
    case b => exact b
    case hacc =>
      rw [acc1_post, Nat.shiftRight_eq_div_pow, bits1_post, Nat.div_lt_iff_lt_mul (by positivity),
        ← pow_add, show bits.val - 8 + 8 = bits.val by omega]
      exact hacc
    case hbv =>
      intro t ht
      rw [acc1_post, Nat.shiftRight_eq_div_pow, bit_div, hbv (8 + t) (by omega), o1_post]
      congr 1; ring
    case hout =>
      intro k hk
      rw [s_post, Slice.set_val_eq, getElem!_set']
      by_cases hko : k = o.val
      · rw [if_pos ⟨hko, by scalar_tac⟩, i_post, UScalar.cast_val_eq, hko]
        unfold byteOf
        rw [show UScalarTy.U8.numBits = 8 from rfl, ← sum_bits]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hbv j (by simp at hj; omega)]
      · rw [if_neg (by tauto)]
        exact hout k (by omega)
    exact ⟨by assumption, by omega, by assumption, by assumption, by assumption, by simp [*]⟩
  · rename_i hlt
    simp only [WP.spec_ok]
    exact ⟨by scalar_tac, rfl, hacc, hbv, hout, rfl⟩
termination_by bits.val
decreasing_by scalar_decr_tac

/-! ## ByteEncode: the outer loop appends one d-bit coefficient at a time -/

/-- The coefficient values of a Rust polynomial. -/
def fvals (f : Array U16 256#usize) : List Nat := f.val.map (·.val)

/-- Bit k of the ByteEncode_d bit stream (Algorithm 5): bit k mod d of F[k / d]. -/
def encBit (d : Nat) (F : List Nat) (k : Nat) : Nat := F[k / d]! / 2 ^ (k % d) % 2

theorem fvals_get (f : Array U16 256#usize) (i : Nat) (h : i < f.val.length) :
    (fvals f)[i]! = (f.val[i]).val := by
  simp [fvals, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, h]

theorem byte_encode_outer_spec (d : U32) (f : Array U16 256#usize) (out : Slice U8)
    (acc bits : U32) (o i : Usize) (hd1 : 1 ≤ d.val) (hd : d.val ≤ 12)
    (hf : ∀ x ∈ f.val, x.val < 2 ^ d.val) (hlen : out.length = 32 * d.val) (hi : i.val ≤ 256)
    (hbits : bits.val < 8) (hdo : 8 * o.val + bits.val = d.val * i.val)
    (hacc : acc.val < 2 ^ bits.val)
    (hbv : ∀ t < bits.val, acc.val / 2 ^ t % 2 = encBit d.val (fvals f) (8 * o.val + t))
    (hout : ∀ k < o.val, (out.val[k]!).val = byteOf (encBit d.val (fvals f)) k) :
    codec.byte_encode_loop0 d f out acc bits o i ⦃ out' =>
      out'.length = out.length ∧
      ∀ k < 32 * d.val, (out'.val[k]!).val = byteOf (encBit d.val (fvals f)) k ⦄ := by
  unfold codec.byte_encode_loop0
  split
  · rename_i hlt
    simp only [ntt.N] at hlt
    have hil : i.val < f.val.length := by rw [ntt.length_val]; scalar_tac
    have hx := hf _ (List.getElem_mem hil)
    have hpd : 2 ^ d.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hd
    have hpb : 2 ^ bits.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdi : d.val * (i.val + 1) ≤ d.val * 256 := Nat.mul_le_mul_left _ (by scalar_tac)
    step*
    -- the accumulator gains the d bits of x = f[i] above its current `bits` bits
    all_goals try (
      have hx1 : i1.val < 2 ^ d.val := by rw [i1_post]; exact hx
      have hxb : i1.val * 2 ^ bits.val < 2 ^ 32 := by
        calc i1.val * 2 ^ bits.val < 2 ^ 12 * 2 ^ 7 :=
              Nat.mul_lt_mul_of_lt_of_le (lt_of_lt_of_le hx1 hpd) hpb (by positivity)
          _ ≤ 2 ^ 32 := by norm_num
      have hi3 : i3.val = i1.val * 2 ^ bits.val := by
        rw [i3_post, i2_post, U16.cast_U32_val_eq, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits, UScalarTy.numBits] using hxb)
      have hacc1 : acc1.val = acc.val + i1.val * 2 ^ bits.val := by
        have e := or_shift_eq_add acc.val i1.val bits.val hacc
        rw [Nat.shiftLeft_eq] at e
        rw [acc1_post, UScalar.val_or, hi3, e])
    case hacc =>
      rw [hacc1, bits1_post, pow_add]
      have : i1.val + 1 ≤ 2 ^ d.val := hx1
      nlinarith
    case hbv =>
      intro t ht
      rw [hacc1]
      by_cases htb : t < bits.val
      · rw [bit_add_low _ _ _ _ htb, hbv t htb]
      · rw [bit_add_high _ _ _ _ hacc (by omega)]
        unfold encBit
        have e : 8 * o.val + t = d.val * i.val + (t - bits.val) := by omega
        rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show t - bits.val < d.val by omega),
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (show t - bits.val < d.val by omega),
          fvals_get f i.val hil, ← i1_post]
    exact ⟨out'_post.trans out1_post5, out'_post1⟩
  · rename_i hge
    simp only [ntt.N] at hge
    simp only [WP.spec_ok]
    have hi256 : i.val = 256 := by scalar_tac
    have ho : o.val = 32 * d.val := by rw [hi256] at hdo; omega
    exact ⟨trivial, fun k hk => hout k (by omega)⟩
termination_by 256 - i.val
decreasing_by scalar_decr_tac

theorem byteEncode_length (d : Nat) (F : List Nat) :
    (Spec.byteEncode d F).length = 32 * d := by
  simp [Spec.byteEncode, Spec.bitsToBytes]; omega

/-- Byte k of the specification is byte k of the bit stream `encBit`. -/
theorem byteEncode_get (d : Nat) (F : List Nat) (k : Nat) (hk : k < 32 * d) :
    (Spec.byteEncode d F)[k]! = byteOf (encBit d F) k := by
  unfold Spec.byteEncode Spec.bitsToBytes byteOf
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp; omega)]
  simp only [Option.map_some, Option.getD_some]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  congr 1
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- **ByteEncode_d.** For 1 ≤ d ≤ 12, coefficients below 2^d and an output buffer of
    32·d bytes, the Rust `byte_encode` succeeds and writes exactly ByteEncode_d(F)
    (FIPS 203 Algorithm 5). -/
@[step]
theorem byte_encode_spec (d : U32) (f : Array U16 256#usize) (out : Slice U8)
    (hd1 : 1 ≤ d.val) (hd : d.val ≤ 12) (hf : ∀ x ∈ f.val, x.val < 2 ^ d.val)
    (hlen : out.length = 32 * d.val) :
    codec.byte_encode d f out ⦃ out' =>
      out'.val.map (·.val) = Spec.byteEncode d.val (fvals f) ⦄ := by
  unfold codec.byte_encode
  step*
  step with byte_encode_outer_spec d f out 0#u32 0#u32 0#usize 0#usize hd1 hd hf hlen
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) as ⟨out', hl, hv⟩
  apply List.ext_getElem (by simp [byteEncode_length, hl, hlen])
  intro k h1 h2
  have hk : k < 32 * d.val := by
    simp only [List.length_map] at h1
    have := hl; have := hlen
    simp only [Slice.length] at *
    omega
  have := hv k hk
  rw [← byteEncode_get _ _ k hk] at this
  simp only [List.getElem_map]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
  simpa using this

/-! ## ByteDecode -/

/-- Bit k of the BytesToBits stream of B (Algorithm 4). -/
def decBit (B : List Nat) (k : Nat) : Nat := B[k / 8]! / 2 ^ (k % 8) % 2

/-- m = 2^d for d < 12, q for d = 12 (Algorithm 6). -/
def decMod (d : Nat) : Nat := if d = 12 then 3329 else 2 ^ d

/-- Coefficient i of ByteDecode_d(B) (Algorithm 6). -/
def decCoeff (d : Nat) (B : List Nat) (i : Nat) : Nat :=
  (∑ j ∈ Finset.range d, decBit B (d * i + j) * 2 ^ j) % decMod d

@[step]
theorem byte_decode_inner_spec (d : U32) (B : List Nat) (f : Array U16 256#usize)
    (acc bits : U32) (idx : Usize) (hd1 : 1 ≤ d.val) (hd : d.val ≤ 12)
    (hbits : bits.val < d.val + 8) (hacc : acc.val < 2 ^ bits.val)
    (hbv : ∀ t < bits.val, acc.val / 2 ^ t % 2 = decBit B (d.val * idx.val + t))
    (hf : ∀ i < idx.val, (f.val[i]!).val = decCoeff d.val B i)
    (hbound : d.val * idx.val + bits.val ≤ 256 * d.val) :
    codec.byte_decode_loop0_loop0 d f acc bits idx ⦃ f' acc' bits' idx' =>
      bits'.val < d.val ∧ d.val * idx'.val + bits'.val = d.val * idx.val + bits.val ∧
      acc'.val < 2 ^ bits'.val ∧
      (∀ t < bits'.val, acc'.val / 2 ^ t % 2 = decBit B (d.val * idx'.val + t)) ∧
      (∀ i < idx'.val, (f'.val[i]!).val = decCoeff d.val B i) ⦄ := by
  unfold codec.byte_decode_loop0_loop0
  split
  · rename_i hge
    have hdb : d.val ≤ bits.val := by scalar_tac
    have hidx : idx.val < 256 := by
      have : d.val * (idx.val + 1) ≤ d.val * 256 := by rw [Nat.mul_succ]; omega
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_mul_le_mul_left this (by omega))
    have hpd : 2 ^ d.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hd
    have hp32 : 2 ^ d.val < 2 ^ 32 := lt_of_le_of_lt hpd (by norm_num)
    have hp32' : 2 ^ d.val < U32.size := by simpa [U32.size, U32.numBits, UScalarTy.numBits] using hp32
    step*
    case h =>
      rw [i_post, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp32']; exact Nat.one_le_two_pow
    have hi' : i.val = 2 ^ d.val := by
      rw [i_post, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_eq_of_lt hp32'
    have hv : v.val = acc.val % 2 ^ d.val := by
      rw [v_post, UScalar.val_and, i1_post, hi', Nat.and_two_pow_sub_one_eq_mod]
    have hvlt : v.val < 2 ^ d.val := hv ▸ Nat.mod_lt _ (by positivity)
    -- the coefficient, reduced mod q when d = 12
    have hcoef : (if d = 12#u32 then ntt.modq v else ok (UScalar.cast .U16 v)) ⦃ c =>
        c.val = v.val % decMod d.val ⦄ := by
      split
      · rename_i h12
        have hd12 : d.val = 12 := by rw [h12]; rfl
        step with ntt.modq_spec v (by rw [hd12] at hvlt; omega) as ⟨c, hc⟩
        rw [hc, decMod, if_pos hd12]
      · rename_i h12
        have hd12 : d.val ≠ 12 := fun h => h12 (UScalar.eq_of_val_eq (by rw [h]; rfl))
        simp only [WP.spec_ok, decMod, if_neg hd12, UScalar.cast_val_eq]
        have : 2 ^ d.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.mod_eq_of_lt (show v.val < 2 ^ UScalarTy.U16.numBits by
          simp [UScalarTy.numBits]; omega), Nat.mod_eq_of_lt hvlt]
    step with hcoef as ⟨c, hc⟩
    step*
    case B => exact B
    case hacc =>
      rw [acc1_post, Nat.shiftRight_eq_div_pow, bits1_post, Nat.div_lt_iff_lt_mul (by positivity),
        ← pow_add, show bits.val - d.val + d.val = bits.val by omega]
      exact hacc
    case hbv =>
      intro t ht
      rw [acc1_post, Nat.shiftRight_eq_div_pow, bit_div, hbv (d.val + t) (by omega), idx1_post]
      congr 1; ring
    case hf =>
      intro j hj
      rw [a_post, Aeneas.Std.Array.set_val_eq, getElem!_set']
      by_cases hji : j = idx.val
      · rw [if_pos ⟨hji, by rw [ntt.length_val]; exact hidx⟩, hc, hv, hji]
        unfold decCoeff
        rw [← sum_bits]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [hbv k (by simp at hk; omega)]
      · rw [if_neg (by tauto)]
        exact hf j (by omega)
    case hbound => rw [idx1_post, bits1_post, Nat.mul_succ]; omega
    refine ⟨f'_post, ?_, f'_post2, f'_post3, f'_post4⟩
    rw [f'_post1, idx1_post, bits1_post, Nat.mul_succ]; omega
  · rename_i hlt
    simp only [WP.spec_ok]
    exact ⟨by scalar_tac, rfl, hacc, hbv, hf⟩
termination_by bits.val
decreasing_by scalar_decr_tac

/-- The byte values of a Rust slice. -/
def bvals (s : Slice U8) : List Nat := s.val.map (·.val)

theorem bvals_get (s : Slice U8) (i : Nat) (h : i < s.val.length) :
    (bvals s)[i]! = (s.val[i]).val := by
  simp [bvals, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, h]

theorem byte_decode_outer_spec (d : U32) (inp : Slice U8) (f : Array U16 256#usize)
    (acc bits : U32) (idx p : Usize) (hd1 : 1 ≤ d.val) (hd : d.val ≤ 12)
    (hlen : inp.length = 32 * d.val) (hp : p.val ≤ 32 * d.val) (hbits : bits.val < d.val)
    (hdo : 8 * p.val = d.val * idx.val + bits.val) (hacc : acc.val < 2 ^ bits.val)
    (hbv : ∀ t < bits.val, acc.val / 2 ^ t % 2 = decBit (bvals inp) (d.val * idx.val + t))
    (hf : ∀ i < idx.val, (f.val[i]!).val = decCoeff d.val (bvals inp) i) :
    codec.byte_decode_loop0 d inp f acc bits idx p ⦃ f' =>
      ∀ i < 256, (f'.val[i]!).val = decCoeff d.val (bvals inp) i ⦄ := by
  unfold codec.byte_decode_loop0
  dsimp only
  split
  · rename_i hlt
    have hpl : p.val < inp.val.length := by scalar_tac
    have hx : (inp.val[p.val]).val < 2 ^ 8 := by have := (inp.val[p.val]).hBounds; simpa using this
    have hpb : 2 ^ bits.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpp : p.val + 1 ≤ 32 * d.val := by
      have : inp.length = inp.val.length := rfl
      omega
    step*
    all_goals try (
      have hx1 : i1.val < 2 ^ 8 := by rw [i1_post]; exact hx
      have hxb : i1.val * 2 ^ bits.val < U32.size := by
        have : i1.val * 2 ^ bits.val < 2 ^ 8 * 2 ^ 11 :=
          Nat.mul_lt_mul_of_lt_of_le hx1 hpb (by positivity)
        simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega
      have hi3 : i3.val = i1.val * 2 ^ bits.val := by
        rw [i3_post, i2_post, U8.cast_U32_val_eq, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt hxb
      have hacc1 : acc1.val = acc.val + i1.val * 2 ^ bits.val := by
        have e := or_shift_eq_add acc.val i1.val bits.val hacc
        rw [Nat.shiftLeft_eq] at e
        rw [acc1_post, UScalar.val_or, hi3, e])
    case hacc =>
      rw [hacc1, bits1_post, pow_add]
      have : i1.val + 1 ≤ 2 ^ 8 := hx1
      nlinarith
    case hbv =>
      intro t ht
      rw [hacc1]
      by_cases htb : t < bits.val
      · rw [bit_add_low _ _ _ _ htb, hbv t htb]
      · rw [bit_add_high _ _ _ _ hacc (by omega)]
        unfold decBit
        have e : d.val * idx.val + t = 8 * p.val + (t - bits.val) := by omega
        rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show t - bits.val < 8 by omega),
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (show t - bits.val < 8 by omega),
          bvals_get inp p.val hpl, ← i1_post]
  · rename_i hge
    simp only [WP.spec_ok]
    have hp32 : p.val = 32 * d.val := by
      have : inp.length = inp.val.length := rfl
      scalar_tac
    have hidx : 256 ≤ idx.val := by
      by_contra h
      have : d.val * idx.val ≤ d.val * 255 := Nat.mul_le_mul_left _ (by omega)
      omega
    exact fun i hi => hf i (by omega)
termination_by 32 * d.val - p.val
decreasing_by scalar_decr_tac

theorem decMod_pos (d : Nat) : 0 < decMod d := by
  unfold decMod; split <;> positivity

/-- Coefficient i of the specification is `decCoeff`. -/
theorem byteDecode_get (d : Nat) (B : List Nat) (hB : B.length = 32 * d) (i : Nat)
    (hi : i < 256) : (Spec.byteDecode d B)[i]! = decCoeff d B i := by
  unfold Spec.byteDecode decCoeff decMod
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, Spec.q]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have : i * d + j < 8 * B.length := by
    have := Nat.mul_le_mul_right d (show i ≤ 255 by omega)
    rw [hB]; omega
  unfold Spec.bytesToBits decBit
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Nat.mul_comm i d]
  rfl

/-- **ByteDecode_d.** For 1 ≤ d ≤ 12 and an input of 32·d bytes, the Rust
    `byte_decode` succeeds, returns exactly ByteDecode_d(B) (FIPS 203 Algorithm 6),
    and every coefficient is below m (so below q when d = 12). -/
@[step]
theorem byte_decode_spec (d : U32) (inp : Slice U8) (hd1 : 1 ≤ d.val) (hd : d.val ≤ 12)
    (hlen : inp.length = 32 * d.val) :
    codec.byte_decode d inp ⦃ f =>
      fvals f = Spec.byteDecode d.val (bvals inp) ∧ ∀ x ∈ f.val, x.val < decMod d.val ⦄ := by
  unfold codec.byte_decode
  step*
  step with byte_decode_outer_spec d inp _ 0#u32 0#u32 0#usize 0#usize hd1 hd hlen
    (by simp) (by simp; omega) (by simp) (by simp) (by simp) (by simp) as ⟨f', hf'⟩
  have hBl : (bvals inp).length = 32 * d.val := by simp [bvals]; exact hlen
  constructor
  · apply List.ext_getElem (by simp [fvals, Spec.byteDecode, ntt.length_val])
    intro i h1 h2
    have hi : i < 256 := by simpa [fvals, ntt.length_val] using h1
    have e1 := hf' i hi
    have e2 := byteDecode_get d.val (bvals inp) hBl i hi
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2] at e2
    rw [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [ntt.length_val]; exact hi)] at e1
    simp only [Option.getD_some] at e1 e2
    rw [e2, ← e1]
    simp [fvals]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < 256 := by rwa [ntt.length_val] at hi
    have e1 := hf' i hi'
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at e1
    simp only [Option.getD_some] at e1
    rw [e1]
    exact Nat.mod_lt _ (decMod_pos _)

end qum
