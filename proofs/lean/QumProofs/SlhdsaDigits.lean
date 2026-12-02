import QumProofs.SlhdsaBytes

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length)

namespace Fips205

theorem digit_lt (xs : Bytes) (start n : Nat) : digit xs start n < 2^n := by
  induction n with
  | zero => simp [digit]
  | succ n ih =>
    rw [digit, pow_succ]
    have h := Nat.mod_lt (xs[(start+n)/8]! >>> (7-(start+n)%8)) (by decide : 0 < 2)
    omega

theorem base2b_length (xs : Bytes) (b count : Nat) : (base2b xs b count).length = count := by
  simp [base2b]

theorem base2b_get (xs : Bytes) (b count i : Nat) (hi : i < count) :
    (base2b xs b count)[i]! = digit xs (i*b) b := by
  have h : i < (List.range count).length := by simpa using hi
  simp [base2b, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem base2b_lt (xs : Bytes) (b count : Nat) (x : Nat) (hx : x ∈ base2b xs b count) :
    x < 2^b := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact digit_lt _ _ _

theorem wotsDigits_length (p : Params) (msg : Bytes) : (wotsDigits p msg).length = p.len := by
  simp [wotsDigits, Params.len, base2b_length]

theorem wotsDigits_lt (p : Params) (msg : Bytes) (i : Nat) (hi : i < p.len) :
    (wotsDigits p msg)[i]! < 16 := by
  have h : i < (wotsDigits p msg).length := by rw [wotsDigits_length]; exact hi
  rw [getElem!_pos (wotsDigits p msg) i h]
  have hm := List.getElem_mem h
  simp only [wotsDigits, List.mem_append] at hm
  rcases hm with hm | hm <;> exact base2b_lt _ 4 _ _ hm

end Fips205

namespace qum.slhdsa.tree

def dvals (s : Slice U32) : List Nat := s.val.map (·.val)
def advals {n : Usize} (s : Array U32 n) : List Nat := s.val.map (·.val)

theorem dvals_length (s : Slice U32) : (dvals s).length = s.length := by simp [dvals, Slice.length]
theorem advals_length {n : Usize} (s : Array U32 n) : (advals s).length = n.val := by simp [advals]

theorem advals_get {n : Usize} (s : Array U32 n) (i : Nat) (hi : i < s.val.length) :
    (advals s)[i]! = s.val[i].val := by
  simp [advals, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem advals_slice {n : Usize} (s : Array U32 n) (v : Slice U32) (i j : Nat)
    (h : v.val = s.val.slice i j) :
    dvals v = Fips205.chunk (advals s) i (j-i) := by
  simp [dvals, advals, h, List.slice, Fips205.chunk]

theorem advals_write {n : Usize} (s out : Array U32 n) (v : Slice U32) (i : Nat)
    (h : out.val = s.val.setSlice! i v.val) :
    advals out = (advals s).setSlice! i (dvals v) := by
  simp [h, advals, dvals]

private theorem get_prepared (x : U8) (idx : Nat) (s : Slice U8) (h : idx < s.val.length)
    (hx : x = s.val[idx]) : x.val = (bvals s)[idx]! := by
  simp [bvals, hx, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem digit_loop_spec (input : Slice U8) (b i : Usize) (acc : U32) (j : Usize)
    (hb : b.val ≤ 14) (hi : i.val < 67) (hfit : (i.val + 1) * b.val ≤ 8 * input.length)
    (hj : j.val ≤ b.val) (hacc : acc.val = Fips205.digit (bvals input) (i.val*b.val) j.val) :
    base_2b_loop0_loop0 input b i acc j ⦃ out =>
      out.val = Fips205.digit (bvals input) (i.val*b.val) b.val ⦄ := by
  unfold base_2b_loop0_loop0
  split
  · rename_i hlt
    have hj' : j.val < b.val := by scalar_tac
    have hind : i.val * b.val ≤ 67*14 := Nat.mul_le_mul (by omega) hb
    have hfit' : i.val*b.val + j.val < 8 * input.val.length := by
      rw [Nat.add_mul, Nat.one_mul] at hfit
      change i.val*b.val + b.val ≤ 8 * input.val.length at hfit
      omega
    have hacc' : acc.val < 2^14 := by
      rw [hacc]
      exact lt_of_lt_of_le (Fips205.digit_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    step as ⟨start, hStart⟩
    step as ⟨bit, hBit⟩
    step as ⟨shifted, hShifted, _⟩
    step as ⟨byteIdx, hByteIdx⟩
    have hByte : byteIdx.val < input.val.length := by
      rw [hByteIdx, hBit, hStart]; omega
    step as ⟨byte, hByteGet⟩
    step as ⟨bitIdx, hBitIdx⟩
    step as ⟨rightShift, hRight, _⟩
    step as ⟨aligned, hAligned, _⟩
    step as ⟨extracted, hExtract, _⟩
    step as ⟨wide, hWide⟩
    step as ⟨joined, hJoined, _⟩
    step as ⟨j', hJ'⟩
    have hShift : shifted.val = acc.val <<< 1 := by
      rw [hShifted]
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftLeft_eq]
      rw [U32.size, U32.numBits]
      change acc.val * 2 < 4294967296
      omega
    have hOne : wide.val = aligned.val % 2 := by
      rw [hWide, U8.cast_U32_val_eq, hExtract, UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    have hOneBit : wide.val < 2 := by rw [hOne]; omega
    have hJoin : joined.val = Fips205.digit (bvals input) (i.val*b.val) j'.val := by
      rw [hJ', Fips205.digit, hJoined, UScalar.val_or, hShift,
        ← Nat.shiftLeft_add_eq_or_of_lt (i := 1) hOneBit, Nat.shiftLeft_eq, hacc, hOne, hAligned,
        get_prepared byte _ input hByte hByteGet, hRight, hBitIdx, hByteIdx, hBit, hStart]
      omega
    have hdec : b.val - j'.val < b.val - j.val := by omega
    exact digit_loop_spec input b i joined j' hb hi hfit (by omega) hJoin
  · have eq : j.val = b.val := by scalar_tac
    simp [WP.spec_ok, hacc, eq]
termination_by b.val - j.val
decreasing_by assumption

private theorem digits_loop_spec (input : Slice U8) (b : Usize) (out : Slice U32) (i : Usize)
    (hb : b.val ≤ 14) (ho : out.length ≤ 67) (hfit : out.length*b.val ≤ 8*input.length) :
    base_2b_loop0 input b out i ⦃ s => s.length = out.length ∧ ∀ k < out.length,
      s.val[k]!.val =
        if i.val ≤ k then Fips205.digit (bvals input) (k*b.val) b.val else out.val[k]!.val ⦄ := by
  unfold base_2b_loop0
  dsimp only
  split
  · rename_i hlt
    have hi : i.val < out.length := by scalar_tac
    have hfit' := le_trans (Nat.mul_le_mul_right b.val (show i.val+1 ≤ out.length by omega)) hfit
    step with digit_loop_spec input b i 0#u32 0#usize hb (by omega) hfit' (by simp) (by rfl)
      as ⟨digit, hDigit⟩
    step as ⟨next, hNext⟩
    step as ⟨i', hI'⟩
    have hlen : next.length = out.length := by simp [hNext, Slice.length, Slice.set]
    have hdec : next.length-i'.val < out.length-i.val := by omega
    step with digits_loop_spec input b next i' hb (by omega) (by rwa [hlen]) as ⟨s, hSLen, hS⟩
    refine ⟨hSLen.trans hlen, fun k hk => ?_⟩
    have hk' : k < out.val.length := hk
    rw [hS k (by omega), hI', hNext, Slice.set_val_eq]
    by_cases hki : k = i.val
    · subst k
      rw [ite_eq_right (by omega), getElem!_pos (out.val.set i.val digit) i.val
        (by simpa using hk'), List.getElem_set_self, hDigit]
      simp
    · have hle : i.val + 1 ≤ k ↔ i.val ≤ k := by omega
      have eq : (out.val.set i.val digit)[k]! = out.val[k]! := by
        rw [getElem!_pos (out.val.set i.val digit) k (by simpa using hk'),
          List.getElem_set_ne (Ne.symm hki), ← getElem!_pos out.val k hk']
      simp only [hle, eq]
  · simp only [WP.spec_ok, true_and]
    intro k hk
    rw [ite_eq_right (by scalar_tac)]
termination_by out.length - i.val
decreasing_by assumption

/-- Algorithm 4 for the WOTS+ and FORS digit widths and buffer sizes. -/
@[step] theorem base_2b_spec (input : Slice U8) (b : Usize) (out : Slice U32)
    (hb : b.val ≤ 14) (ho : out.length ≤ 67) (hfit : out.length*b.val ≤ 8*input.length) :
    base_2b input b out ⦃ s => s.length = out.length ∧
      dvals s = Fips205.base2b (bvals input) b.val out.length ⦄ := by
  unfold base_2b
  step with digits_loop_spec input b out 0#usize hb ho hfit as ⟨s, hLen, hS⟩
  refine ⟨hLen, ?_⟩
  apply List.ext_getElem (by rw [dvals_length, Fips205.base2b_length, hLen])
  intro k hk hbase
  have h : k < out.length := by simpa [Fips205.base2b_length] using hbase
  have hval : k < s.val.length := by
    change k < s.length
    omega
  rw [← getElem!_pos (dvals s) k hk, ← getElem!_pos _ k hbase, Fips205.base2b_get _ _ _ _ h]
  have eq : (dvals s)[k]! = s.val[k]!.val := by
    simp [dvals, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hval]
  rw [eq, hS _ h]
  simp

private theorem checksum_loop_spec (digits : Array U32 67#usize) (sum : U32)
    (len1 i : Usize) (hLen : len1.val ≤ 64) (hI : i.val ≤ len1.val)
    (hDigit : ∀ j < len1.val, (advals digits)[j]! ≤ 15) (hSum : sum.val ≤ 15 * i.val) :
    wots_digits_loop digits len1 sum i ⦃ out => out.val ≤ 15 * len1.val ∧
      out.val = sum.val + ((((advals digits).take len1.val).drop i.val).map (15 - ·)).sum ⦄ := by
  unfold wots_digits_loop
  split
  · rename_i hlt
    have hi : i.val < len1.val := by scalar_tac
    have hi' : i.val < digits.val.length := by simp; omega
    step as ⟨d, hd⟩
    have hdigit : d.val = (advals digits)[i.val]! := by rw [hd, advals_get digits _ hi']
    have hb : d.val ≤ 15 := hdigit ▸ hDigit _ hi
    step as ⟨s, hs, _⟩
    step as ⟨sum', hSum'⟩
    step as ⟨i', hI'⟩
    have ha : i.val < (advals digits).length := by rw [advals_length]; change i.val < 67; omega
    have hl : i.val < ((advals digits).take len1.val).length := by
      rw [List.length_take, advals_length]
      change i.val < min len1.val 67
      omega
    have hGet : ((advals digits).take len1.val)[i.val] = d.val := by
      rw [List.getElem_take, ← getElem!_pos (advals digits) i.val ha]
      exact hdigit.symm
    have hsum' : sum'.val ≤ 15 * i'.val := by scalar_tac
    have hdec : len1.val - i'.val < len1.val - i.val := by omega
    step with checksum_loop_spec digits sum' len1 i' hLen (by omega) hDigit hsum'
      as ⟨out, hBound, hOut⟩
    refine ⟨hBound, ?_⟩
    rw [hOut, hSum', hs, hI', List.drop_eq_getElem_cons hl, hGet, List.map_cons, List.sum_cons]
    omega
  · have hi : i.val = len1.val := by scalar_tac
    have hdrop : ((advals digits).take len1.val).drop i.val = [] := by
      rw [hi]; simp
    simp only [WP.spec_ok, hdrop, List.map_nil, List.sum_nil, Nat.add_zero, and_true]
    omega
termination_by len1.val - i.val
decreasing_by assumption

private theorem toByte_drop (x : Nat) : (Fips205.toByte x 4).drop 2 = Fips205.toByte x 2 := by
  simp [Fips205.toByte, List.range_succ]

@[step] theorem wots_digits_spec (p : Params) (msg : Slice U8) (hn : p.n.val ≤ 32)
    (hl : msg.length = p.n.val) :
    wots_digits p msg ⦃ out =>
      (advals out).take (2*p.n.val + 3) = Fips205.wotsDigits
        ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩ (bvals msg) ⦄ := by
  unfold wots_digits
  step as ⟨len1, hLen1⟩
  have hBound : len1.val ≤ 64 := by omega
  step as ⟨s, back, _, hS, hBack⟩
  step with base_2b_spec msg 4#usize s (by decide) (by omega) (by scalar_tac) as ⟨ds, hDsLen, hDs⟩
  let digits := back ds
  have hPrefix : (advals digits).take len1.val = Fips205.base2b (bvals msg) 4 len1.val := by
    have hLen : (dvals ds).length = len1.val := by rw [dvals_length, hDsLen, hS]
    rw [show digits = back ds from rfl, advals_write _ _ _ _ (hBack ds)]
    have hFit : 0 + (dvals ds).length ≤ (advals (Array.repeat 67#usize 0#u32)).length := by
      rw [advals_length, Nat.zero_add, hLen]; change len1.val ≤ 67; omega
    have hTake := take_after_copy (advals (Array.repeat 67#usize 0#u32)) (dvals ds) 0 hFit
    simpa only [Nat.zero_add, hLen, List.take_zero, List.nil_append, hDs, hS,
      Fips205.base2b_length] using hTake
  have hDig : ∀ j < len1.val, (advals digits)[j]! ≤ 15 := by
    intro j hj
    have hv : j < (advals digits).length := by rw [advals_length]; change j < 67; omega
    have ht : j < ((advals digits).take len1.val).length := by
      rw [hPrefix, Fips205.base2b_length]; exact hj
    have he : ((advals digits).take len1.val)[j]! = (advals digits)[j]! := by
      rw [getElem!_pos ((advals digits).take len1.val) j ht,
        getElem!_pos (advals digits) j hv, List.getElem_take]
    rw [← he, hPrefix, Fips205.base2b_get _ _ _ _ hj]
    exact Nat.le_of_lt_succ (Fips205.digit_lt _ _ 4)
  step with checksum_loop_spec digits 0#u32 len1 0#usize hBound (by simp) hDig (by simp)
    as ⟨sum, hSumBound, hSum⟩
  have hSumLt : sum.val < 2^28 := by omega
  step as ⟨shifted, hShifted, _⟩
  step as ⟨encoded, hEncoded⟩
  step as ⟨tail, hTail, hTailLen⟩
  step as ⟨endIdx, hEnd⟩
  step as ⟨t, put, _, hT, hPut⟩
  step with base_2b_spec tail 4#usize t (by decide) (by scalar_tac) (by scalar_tac)
    as ⟨cs, hCsLen, hCs⟩
  have hC : (dvals cs).length = 3 := by rw [dvals_length, hCsLen, hT, hEnd]; omega
  have ht : bvals tail = Fips205.toByte (sum.val * 16) 2 := by
    have hshift : shifted.val = sum.val * 16 := by
      rw [hShifted, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        rw [U32.size, U32.numBits]; change sum.val * 16 < 4294967296; omega)]
    rw [show bvals tail = (abytes encoded).drop 2 by simp [bvals, abytes, hTail], hEncoded,
      toByte_drop, hshift]
  have hend : 2*p.n.val + 3 = len1.val + (dvals cs).length := by rw [hLen1, hC]
  rw [advals_write _ _ _ _ (hPut cs), hend,
    take_after_copy _ _ _ (by rw [advals_length, hC]; change len1.val+3 ≤ 67; omega), hPrefix, hCs, ht]
  have hSum' : sum.val = ((Fips205.base2b (bvals msg) 4 len1.val).map (15 - ·)).sum := by
    change sum.val = 0 + (((advals digits).take len1.val).drop 0 |>.map (15 - ·)).sum at hSum
    simpa only [hPrefix, List.drop_zero, Nat.zero_add] using hSum
  rw [hSum', hT, hEnd, show len1.val + 3 - len1.val = 3 by omega, hLen1]
  rfl

end qum.slhdsa.tree
