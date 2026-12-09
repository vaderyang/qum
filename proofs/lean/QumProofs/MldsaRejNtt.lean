import QumProofs.MldsaNtt
import QumProofs.MldsaHash
import QumProofs.KeccakPrims
import QumProofs.Fips204

open Aeneas Aeneas.Std Result

namespace qum.mldsa.sampling

open arith (Coefficients toPoly)

private def fromTriples (bytes : List Nat) : List Nat :=
  (Fips204.triples bytes).filterMap (fun (x,y,z) => Fips204.coeffFromThreeBytes x y z)

private def coeffPrefix (a : Coefficients) (n : Nat) : List Nat :=
  (a.val.take n).map (·.val)

private theorem prefix_len (a : Coefficients) (n : Nat) (hn : n ≤ 256) :
    (coeffPrefix a n).length = n := by simp [coeffPrefix, Nat.min_eq_left hn]

private theorem prefix_next (a : Coefficients) (n : Usize) (x : U32) (hn : n.val < 256) :
    coeffPrefix (a.set n x) (n.val+1) = coeffPrefix a n.val ++ [x.val] := by
  simp only [coeffPrefix, Array.set_val_eq]
  have h : n.val < (a.val.set n.val x).length := by simpa using hn
  rw [List.take_succ_eq_append_getElem h, List.getElem_set_self, List.take_set_of_le (le_refl _)]
  simp

private theorem byte_at {n : Usize} (data : Array U8 n) (i : Nat) (h : i < data.val.length) :
    (abytes data)[i]! = data.val[i].val := by
  rw [abytes, getElem!_pos (data.val.map (fun b : U8 => b.val)) i (by simpa using h)]
  exact List.getElem_map (fun b : U8 => b.val)

private theorem next_triple (data : List Nat) (i : Nat) (hi : i+2 < data.length) :
    Fips204.triples (data.drop i) =
      (data[i]!, data[i+1]!, data[i+2]!) :: Fips204.triples (data.drop (i+3)) := by
  conv_lhs =>
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega)]
  simp [Fips204.triples, getElem!_pos, show i < data.length by omega, show i+1 < data.length by omega, hi]

private theorem ors_value (x y z : Nat) (hx : x < 256) (hy : y < 256) :
    x ||| (y <<< 8) ||| ((z % 128) <<< 16) = x + 256*y + 65536*(z % 128) := by
  rw [Nat.or_comm x, ← Nat.shiftLeft_add_eq_or_of_lt hx]
  have hh : (y <<< 8) + x < 2^16 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hh, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

private theorem cons_triple (lo mid hi : Nat) (rest : List (Nat × Nat × Nat)) :
    ((lo,mid,hi) :: rest).filterMap (fun (a,b,c) => Fips204.coeffFromThreeBytes a b c) =
      (let x := lo + 256*mid + 65536*(hi % 128)
       (if x < Fips204.q then [x] else [])) ++
        rest.filterMap (fun (a,b,c) => Fips204.coeffFromThreeBytes a b c) := by
  by_cases h : lo + 256*mid + 65536*(hi % 128) < Fips204.q <;>
    simp [Fips204.coeffFromThreeBytes, h]

private theorem rej_loop (out : Coefficients) (bytes : Array U8 894#usize) (n i : Usize)
    (hn : n.val ≤ 256) (hi : i.val % 3 = 0) :
    rej_ntt_poly_loop out bytes n i ⦃ filled count =>
      count.val ≤ 256 ∧ coeffPrefix filled count.val =
        (coeffPrefix out n.val ++ fromTriples ((abytes bytes).drop i.val)).take 256 ⦄ := by
  unfold rej_ntt_poly_loop
  split
  · rename_i hlt
    simp only [arith.N] at hlt
    split
    · rename_i hit
      simp only [REJ_NTT_BYTES] at hit
      have hiBound : i.val + 2 < 894 := by scalar_tac
      have hlen : (abytes bytes).length = 894 := by simp [abytes]
      have htri := next_triple (abytes bytes) i.val (by rw [hlen]; exact hiBound)
      step as ⟨lo, hlo⟩
      step as ⟨loW, hloW⟩
      step as ⟨i1, hi1⟩
      step as ⟨mid, hmid⟩
      step as ⟨midW, hmidW⟩
      step as ⟨midS, hmidS, _⟩
      step as ⟨loMid, hLoMid, _⟩
      step as ⟨i2, hi2⟩
      step as ⟨hiB, hhiB⟩
      step as ⟨hiMasked, hhiMasked, _⟩
      step as ⟨hiW, hhiW⟩
      step as ⟨hiS, hhiS, _⟩
      step as ⟨x, hx, _⟩
      have hmask : hiMasked.val = hiB.val % 128 := by
        simp only [hhiMasked, UScalar.val_and, show (127#u8).val = 2^7-1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
      have hvalue : x.val = lo.val + 256*mid.val + 65536*(hiB.val % 128) := by
        simp only [hx, UScalar.val_or, hLoMid, hloW, U8.cast_U32_val_eq,
          hmidS, hmidW, hhiS, hhiW, hmask]
        have h₁ : (mid.val <<< 8) % U32.size = mid.val <<< 8 :=
          Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; scalar_tac)
        have h₂ : ((hiB.val % 128) <<< 16) % U32.size = (hiB.val % 128) <<< 16 :=
          Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; scalar_tac)
        rw [h₁, h₂]
        exact ors_value _ _ _ (by scalar_tac) (by scalar_tac)
      have hlov : (abytes bytes)[i.val]! = lo.val := by rw [hlo]; apply byte_at
      have hmidv : (abytes bytes)[i.val+1]! = mid.val := by rw [hmid, ← hi1]; apply byte_at
      have hhiv : (abytes bytes)[i.val+2]! = hiB.val := by rw [hhiB, ← hi2]; apply byte_at
      have htail : fromTriples ((abytes bytes).drop i.val) =
          (if x.val < Fips204.q then [x.val] else []) ++ fromTriples ((abytes bytes).drop (i.val+3)) := by
        rw [fromTriples, htri, hlov, hmidv, hhiv]
        rw [cons_triple]
        simp only [← hvalue, fromTriples]
      simp only [arith.Q]
      split
      · rename_i hxlt
        have hgood : x.val < Fips204.q := by unfold Fips204.q; scalar_tac
        step as ⟨a, ha⟩
        step as ⟨n1, hn1⟩
        step as ⟨k, hk⟩
        step with rej_loop a bytes n1 k (by scalar_tac) (by omega)
          as ⟨filled, count, hc, he⟩
        refine ⟨hc, ?_⟩
        rw [he, ha, hn1, prefix_next _ _ _ (by scalar_tac), htail, hk]
        simp [hgood, List.append_assoc]
      · rename_i hxge
        have hbad : ¬ x.val < Fips204.q := by unfold Fips204.q; scalar_tac
        step as ⟨k, hk⟩
        step with rej_loop out bytes n k hn (by omega) as ⟨filled, count, hc, he⟩
        exact ⟨hc, by simpa [htail, hk, hbad] using he⟩
    · rename_i hge
      simp only [REJ_NTT_BYTES] at hge
      have hzero : ((abytes bytes).drop i.val) = [] := List.drop_eq_nil_of_le (by simp [abytes]; scalar_tac)
      simp [hn, hzero, fromTriples, Fips204.triples, List.take_of_length_le, prefix_len]
  · rename_i hge
    simp only [arith.N] at hge
    have hn' : n.val = 256 := by scalar_tac
    simp [hn', prefix_len]
termination_by Usize.max - i.val
decreasing_by all_goals scalar_decr_tac

private theorem takePoly_eq (filled : Coefficients) (count : Usize) (xs : List Nat)
    (hc : count.val ≤ 256) (hout : coeffPrefix filled count.val = xs.take 256) :
    (if decide (count = 256#usize) then some (toPoly filled) else none) = Fips204.takePoly xs := by
  have eqCount : (xs.take 256).length = count.val := by rw [← hout, prefix_len _ _ hc]
  simp only [Fips204.takePoly, List.size_toArray, Fips204.n, decide_eq_true_eq, eqCount]
  have hiff : count = 256#usize ↔ count.val = 256 := by scalar_tac
  simp only [hiff]
  split
  · rename_i hfull
    congr 1
    rw [← hout, toPoly, coeffPrefix, hfull, List.take_of_length_le (by simp)]
  · rfl

/-- Algorithm 30 samples the first 256 eligible coefficients of the verified
    SHAKE128 stream, or reports exhaustion within the Appendix C limit. -/
theorem rej_ntt_poly_spec (input : Array U8 34#usize) (out : Coefficients) :
    rej_ntt_poly input out ⦃ accepted poly =>
      (if accepted then some (toPoly poly) else none) = Fips204.rejNTTPoly (abytes input) ⦄ := by
  unfold rej_ntt_poly
  step as ⟨seed, hseed⟩
  step as ⟨dst, back, hd, hb⟩
  step with keccak.shake128_spec seed dst as ⟨s, hs, hbytes⟩
  let bytes := back s
  have hdst : dst.length = (894#usize).val := by rw [Slice.length, hd, Array.length_eq]
  have hsize : s.val.length = (894#usize).val := hs.trans hdst
  have he : abytes (back s) = Fips202.shake128 (abytes input) Fips204.rejNTTBytes := by
    rw [hb, abytes_from_slice _ _ hsize, hbytes, hdst, hseed, bvals_to_slice]
    rfl
  step with rej_loop out bytes 0#usize 0#usize (by decide) (by decide)
    as ⟨filled, count, hc, hp⟩
  simpa only [arith.N, Fips204.rejNTTPoly, fromTriples] using
    takePoly_eq filled count (fromTriples (Fips202.shake128 (abytes input) Fips204.rejNTTBytes))
    hc (by simpa [coeffPrefix, he] using hp)

private def halfBytes (bytes : List Nat) : List Nat :=
  bytes.flatMap (fun b => [b % 16, b / 16])

private theorem halfBytes_length (bytes : List Nat) : (halfBytes bytes).length = 2 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b rest ih => simp [halfBytes] at ih ⊢; omega

private theorem halfBytes_drop (bytes : List Nat) (i : Nat) (hi : i / 2 < bytes.length) :
    (halfBytes bytes).drop i =
      (if i % 2 = 0 then bytes[i/2]! % 16 else bytes[i/2]! / 16) ::
        (halfBytes bytes).drop (i + 1) := by
  induction bytes generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases h : i < 2
    · have h' : i = 0 ∨ i = 1 := by omega
      rcases h' with rfl | rfl <;> simp [halfBytes]
    · have h₂ : (i-2) % 2 = i % 2 := by omega
      have hi' : (i-2) / 2 < xs.length := by simp at hi; omega
      have hx : (x :: xs)[i / 2]! = xs[(i-2) / 2]! := by
        have he : i/2 = (i-2)/2+1 := by omega
        simp [he]
      simpa [halfBytes, List.drop_cons, show i-1-1 = i-2 by omega,
        show i-2+1 = i-1 by omega, show i ≠ 0 by omega,
        show i-1 ≠ 0 by omega, h₂, hx] using ih (i-2) hi'

private def boundedValues (eta : Nat) (bytes : List Nat) (i : Nat) : List Nat :=
  ((halfBytes bytes).drop i).filterMap (Fips204.coeffFromHalfByte eta)

private theorem half_value (x i : Nat) (hx : x < 256) :
    (x >>> ((i%2)*4)) % 16 = if i % 2 = 0 then x % 16 else x / 16 := by
  by_cases h : i % 2 = 0
  · simp [h]
  · have h' : i % 2 = 1 := by omega
    simp [h', Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show x / 16 < 16 by omega)]

private theorem mod5_nibble_spec (b : U32) (hb : b.val < 16) :
    mod5_nibble b ⦃ r => r.val = b.val % 5 ⦄ := by
  unfold mod5_nibble
  step*
  all_goals simp_all [Nat.shiftRight_eq_div_pow] <;> omega

private theorem bounded_loop (eta : U32) (out : Coefficients) (bytes : Array U8 481#usize)
    (limit : U32) (n i : Usize) (hn : n.val ≤ 256)
    (heta : eta.val = 2 ∨ eta.val = 4)
    (hl : limit.val = if eta.val = 2 then 15 else 9) :
    rej_bounded_poly_loop eta out bytes limit n i ⦃ filled count =>
      count.val ≤ 256 ∧ coeffPrefix filled count.val =
        (coeffPrefix out n.val ++ boundedValues eta.val (abytes bytes) i.val).take 256 ⦄ := by
  unfold rej_bounded_poly_loop
  split
  · rename_i hlt
    simp only [arith.N] at hlt
    simp only [REJ_BOUNDED_BYTES]
    step as ⟨budget, hbudget⟩
    split
    · rename_i hit
      have hiBound : i.val / 2 < (abytes bytes).length := by rw [abytes_length]; scalar_tac
      step as ⟨index, hindex⟩
      step as ⟨v, hv⟩
      step as ⟨parity, hParity⟩
      step as ⟨shift, hShift⟩
      step as ⟨w, hw, _⟩
      step as ⟨wMask, hMask, _⟩
      step as ⟨b, hb⟩
      have hByte : (abytes bytes)[i.val/2]! = v.val := by rw [hv, ← hindex]; apply byte_at
      have hB : b.val = if i.val % 2 = 0 then v.val % 16 else v.val / 16 := by
        rw [hb, U8.cast_U32_val_eq, hMask, UScalar.val_and, hw, hShift, hParity]
        simp only [show (15#u8).val = 2^4-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        exact half_value _ _ (by scalar_tac)
      have htail : boundedValues eta.val (abytes bytes) i.val =
          (Fips204.coeffFromHalfByte eta.val b.val).toList ++
          boundedValues eta.val (abytes bytes) (i.val+1) := by
        unfold boundedValues
        rw [halfBytes_drop _ _ hiBound, hByte, ← hB, List.filterMap_cons]
        cases Fips204.coeffFromHalfByte eta.val b.val <;> rfl
      have hcandidate (r : U32) (hr : r.val =
          if eta.val = 2 then b.val % 5 else b.val) (hbnd : b.val < limit.val) :
          Fips204.coeffFromHalfByte eta.val b.val = some (Fips204.modQ (eta.val - (r.val : Int))) := by
        rcases heta with h | h <;> simp [h, hl, hr] at hbnd ⊢
        · simp [Fips204.coeffFromHalfByte, hbnd]
        · simp [Fips204.coeffFromHalfByte, hbnd]
      have hexcluded (hbnd : ¬ b.val < limit.val) : Fips204.coeffFromHalfByte eta.val b.val = none := by
        rcases heta with h | h <;> simp [h, hl] at hbnd <;>
          simp [Fips204.coeffFromHalfByte, h, hbnd]
      have hpush :
          (if b < limit then do
              let r ← if eta = 2#u32 then mod5_nibble b else ok b
              let e ← lift (UScalar.hcast .I32 eta)
              let s ← lift (UScalar.hcast .I32 r)
              let d ← e - s
              let a ← arith.from_signed d
              let out1 ← Array.update out n a
              let n1 ← n + 1#usize
              ok (out1,n1)
            else ok (out,n)) ⦃ out1 n1 => n1.val ≤ 256 ∧
              coeffPrefix out1 n1.val = coeffPrefix out n.val ++
                (Fips204.coeffFromHalfByte eta.val b.val).toList ⦄ := by
        split
        · rename_i hbnd
          have hbl : b.val < limit.val := hbnd
          have hres : (if eta = 2#u32 then mod5_nibble b else ok b) ⦃ r =>
              r.val = if eta.val = 2 then b.val % 5 else b.val ⦄ := by
            split
            · rename_i h
              step with mod5_nibble_spec b (by rw [hB]; split <;> scalar_tac) as ⟨r, hr⟩
              have h' : eta.val = 2 := by scalar_tac
              simpa [h'] using hr
            · rename_i h
              have h' : eta.val ≠ 2 := by scalar_tac
              simp [h']
          step with hres as ⟨r, hr⟩
          have hEta : eta.val ≤ 4 := by omega
          have hRes : r.val ≤ 14 := by
            rw [hl] at hbl
            by_cases h : eta.val = 2 <;> simp [h, hr] at hbl ⊢ <;> omega
          step as ⟨e, he⟩
          step as ⟨r1, hr1⟩
          have hcast (x : U32) (hx : x.val ≤ 14) : (UScalar.hcast .I32 x).val = x.val := by
            rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
          have he' : e.val = eta.val := by rw [he, hcast _ (by omega)]
          have hr' : r1.val = r.val := by rw [hr1, hcast _ hRes]
          step as ⟨d, hd⟩
          have hdiff : d.val = (eta.val : Int) - (r.val : Int) := by
            rw [hd, he', hr']
          step with arith.from_signed_spec d (by rw [hdiff]; simp [Fips204.q]; omega)
            (by rw [hdiff]; simp [Fips204.q]; omega) as ⟨a, ha, _⟩
          step as ⟨out1, ho⟩
          step as ⟨n1, hn1⟩
          refine ⟨by scalar_tac, ?_⟩
          rw [ho, hn1, prefix_next _ _ _ (by scalar_tac), hcandidate r hr hbl, ha, hdiff]
          rfl
        · rename_i hbnd
          simp [hn, hexcluded hbnd]
      step with hpush as ⟨out1, n1, hn1, hOut⟩
      step as ⟨i1, hi1⟩
      step with bounded_loop eta out1 bytes limit n1 i1 hn1 heta hl as ⟨filled, count, hc, hp⟩
      refine ⟨hc, ?_⟩
      rw [hp, hOut, hi1, htail, List.append_assoc]
    · rename_i hge
      have hdrop : (halfBytes (abytes bytes)).drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        rw [halfBytes_length, abytes_length]
        scalar_tac
      simp [hn, boundedValues, hdrop, List.take_of_length_le, prefix_len]
  · rename_i hge
    simp only [arith.N] at hge
    have hn' : n.val = 256 := by scalar_tac
    simp [hn', prefix_len]
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

/-- Algorithm 31 samples the first 256 eligible nibbles of SHAKE256. -/
theorem rej_bounded_poly_spec (input : Array U8 66#usize) (eta : U32) (out : Coefficients)
    (heta : eta.val = 2 ∨ eta.val = 4) :
    rej_bounded_poly input eta out ⦃ accepted poly =>
      (if accepted then some (toPoly poly) else none) = Fips204.rejBoundedPoly eta.val (abytes input) ⦄ := by
  unfold rej_bounded_poly
  step as ⟨seed, hseed⟩
  step as ⟨dst, back, hd, hb⟩
  step with keccak.shake256_spec seed dst as ⟨s, hs, hbytes⟩
  have hdst : dst.length = (481#usize).val := by rw [Slice.length, hd, Array.length_eq]
  have hsize : s.val.length = (481#usize).val := hs.trans hdst
  have he : abytes (back s) = Fips202.shake256 (abytes input) Fips204.rejBoundedBytes := by
    rw [hb, abytes_from_slice _ _ hsize, hbytes, hdst, hseed, bvals_to_slice]
    rfl
  have hchoose : (if eta = 2#u32 then ok (back s,15#u32) else ok (back s,9#u32)) ⦃ bytes limit =>
      bytes = back s ∧ limit.val = if eta.val = 2 then 15 else 9 ⦄ := by
    split
    · rename_i h
      simp [show eta.val = 2 by scalar_tac]
    · rename_i h
      simp [show eta.val ≠ 2 by scalar_tac]
  step with hchoose as ⟨bytes, limit, hB, hL⟩
  step with bounded_loop eta out bytes limit 0#usize 0#usize (by decide) heta hL
    as ⟨filled, count, hc, hp⟩
  step
  step
  simpa only [arith.N, Fips204.rejBoundedPoly, boundedValues, halfBytes, List.drop_zero] using
    takePoly_eq filled count
      (boundedValues eta.val (Fips202.shake256 (abytes input) Fips204.rejBoundedBytes) 0) hc
      (by simpa [coeffPrefix, hB, he] using hp)

end qum.mldsa.sampling
