import QumProofs.SlhdsaBytes

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length)

namespace qum.slhdsa.tree

private theorem select_byte (value next : U8) (active : Bool) :
    let mask : U8 := if active then 255#u8 else 0#u8
    (value &&& ~~~mask) ||| (next &&& mask) = if active then next else value := by
  cases active <;> apply UScalar.eq_of_val_eq <;> simp
  · change value.val &&& (2^8 - 1) = value.val
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (show value.val < 2^8 from value.bv.isLt)
  · change value.val &&& 0 ||| next.val = next.val
    simp

private theorem select_loop_spec (value : Slice U8) (next : Array U8 32#usize)
    (mask : U8) (active : Bool) (i : Usize) (h : value.length ≤ 32)
    (hm : mask = if active then 255#u8 else 0#u8) :
    chain_loop0_loop0 value next mask i ⦃ out =>
      out.length = value.length ∧ ∀ k < value.length,
        out.val[k]! = if i.val ≤ k ∧ active then next.val[k]! else value.val[k]! ⦄ := by
  unfold chain_loop0_loop0
  dsimp only
  split
  · step as ⟨i2, i2_post⟩
    step as ⟨i3, i3_post⟩
    step as ⟨i4, i4_post, _⟩
    step as ⟨i5, i5_post⟩
    step as ⟨i6, i6_post, _⟩
    step as ⟨i7, i7_post, _⟩
    step as ⟨s, s_post⟩
    step as ⟨i8, i8_post⟩
    have hlen : s.length = value.length := by simp [s_post, Slice.length, Slice.set]
    step with select_loop_spec s next mask active i8 (by omega) hm as ⟨out, hout, hget⟩
    refine ⟨hout.trans hlen, fun k hk => ?_⟩
    have hk' : k < value.val.length := hk
    have hi' : i.val < value.val.length := by scalar_tac
    have hv : value.val.length ≤ 32 := h
    have hNext : i.val < next.val.length := by simp; omega
    have hbyte : i7 = if active then next.val[i.val]! else value.val[i.val]! := by
      rw [show i7 = (i2 &&& ~~~mask) ||| (i5 &&& mask) by
        apply UScalar.eq_of_val_eq
        rw [i7_post, UScalar.val_or, i4_post, i6_post, i3_post]
        rfl]
      rw [hm, select_byte, i2_post, i5_post, getElem!_pos value.val i.val hi',
        getElem!_pos next.val i.val hNext]
    rw [hget k (by omega), i8_post, s_post, Slice.set_val_eq]
    by_cases e : k = i.val
    · subst k
      rw [ite_eq_right (by omega), getElem!_pos (value.val.set i.val i7) i.val
        (by simpa using hi'), List.getElem_set_self,
        hbyte]
      simp
    · have hcomp : i.val + 1 ≤ k ↔ i.val ≤ k := by omega
      have hEq : (value.val.set i.val i7)[k]! = value.val[k]! := by
        rw [getElem!_pos (value.val.set i.val i7) k (by simpa using hk'),
          List.getElem_set_ne (Ne.symm e), ← getElem!_pos value.val k hk']
      simp only [hcomp, hEq]
  · simp only [WP.spec_ok, true_and]
    intro k hk
    rw [ite_eq_right (by scalar_tac)]
termination_by value.length - i.val
decreasing_by scalar_decr_tac

private theorem get_bvals (s : Slice U8) (i : Nat) (hi : i < s.length) :
    (bvals s)[i]! = s.val[i]!.val := by
  have h : i < s.val.length := hi
  simp [bvals, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem get_node (node : Array U8 32#usize) (n i : Nat) (hi : i < n) (hn : n ≤ 32) :
    (nodeBytes n node)[i]! = node.val[i]!.val := by
  have h : i < node.val.length := by simp; omega
  have htake : i < ((node.val.map (·.val)).take n).length := by simp; omega
  simp [nodeBytes, abytes, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, hi]

private theorem select_spec (value : Slice U8) (next : Array U8 32#usize)
    (active : Bool) (h : value.length ≤ 32) :
    chain_loop0_loop0 value next (if active then 255#u8 else 0#u8) 0#usize ⦃ out =>
      out.length = value.length ∧
      bvals out = if active then nodeBytes value.length next else bvals value ⦄ := by
  step with select_loop_spec value next _ active 0#usize h rfl as ⟨out, hout, hget⟩
  refine ⟨hout, ?_⟩
  cases active <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    apply List.ext_getElem (by simp [bvals_length, hout, nodeBytes_length _ _ h])
  · intro k ho hv
    have hk : k < value.length := by rwa [bvals_length] at hv
    rw [← getElem!_pos (bvals out) k ho, ← getElem!_pos (bvals value) k hv, get_bvals out _ (by omega),
      get_bvals value _ hk, hget k hk]
    simp
  · intro k ho hv
    have hk : k < value.length := by rwa [bvals_length, hout] at ho
    rw [← getElem!_pos (bvals out) k ho, ← getElem!_pos (nodeBytes value.length next) k hv,
      get_bvals out _ (by omega),
      get_node next _ _ hk h, hget k hk]
    simp

private theorem before_bit (j limit tmp : U32) (hj : j.val ≤ 15) (hl : limit.val ≤ 15)
    (ht : tmp.val = (core.num.U32.wrapping_sub j limit).val >>> 31) :
    tmp.val = if j.val < limit.val then 1 else 0 := by
  rw [ht, core.num.U32.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow]
  simp only [UScalar.size_def, UScalarTy.numBits]
  change ((j.val + (4294967296 - limit.val)) % 4294967296) / 2147483648 = _
  split <;> omega

private theorem mask_spec (a b : U32) (pa pb : Prop) [Decidable pa] [Decidable pb]
    (ha : a.val = if pa then 1 else 0) (hb : b.val = if pb then 1 else 0) :
    core.num.U8.wrapping_sub 0#u8 (UScalar.cast .U8 ((a ^^^ 1#u32) &&& b)) =
      if ¬pa ∧ pb then 255#u8 else 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U8.wrapping_sub_val_eq, UScalar.cast_val_eq, UScalar.val_and, UScalar.val_xor, ha, hb]
  by_cases hpa : pa <;> by_cases hpb : pb <;> simp [hpa, hpb, U8.size, U8.numBits, UScalarTy.numBits]

private theorem chain_interval_step (pkSeed : Fips205.Bytes) (base : Fips205.TreeAddress)
    (keyPair i start stop step : Nat) (value : Fips205.Bytes) :
    let next := if start ≤ step ∧ step < stop then
        Fips205.hash pkSeed (Fips205.address base 0 keyPair i step) value else value
    Fips205.chain pkSeed base keyPair i (max start (step + 1)) next (stop - max start (step + 1)) =
      Fips205.chain pkSeed base keyPair i (max start step) value (stop - max start step) := by
  dsimp only
  by_cases hs : start ≤ step
  · rw [Nat.max_eq_right hs, Nat.max_eq_right (by omega : start ≤ step + 1)]
    by_cases he : step < stop
    · rw [ite_eq_left ⟨hs, he⟩, show stop - step = stop - (step + 1) + 1 by omega, Fips205.chain]
    · rw [ite_eq_right (by tauto), show stop - (step + 1) = 0 by omega, show stop - step = 0 by omega]
      rfl
  · rw [ite_eq_right (by tauto), Nat.max_eq_left (by omega : step ≤ start),
      Nat.max_eq_left (by omega : step + 1 ≤ start)]

private theorem chain_loop_spec (pkSeed : Slice U8) (base : TreeAddress)
    (keyPair index start stop : U32) (value : Slice U8) (j : U32)
    (hn : pkSeed.length ≤ 32) (hl : value.length = pkSeed.length)
    (hs : start.val ≤ 15) (he : stop.val ≤ 15) (hj : j.val ≤ 15) :
    chain_loop0 pkSeed base keyPair index start stop value j ⦃ out =>
      out.length = value.length ∧ bvals out =
        Fips205.chain (bvals pkSeed) base.spec keyPair.val index.val (max start.val j.val)
          (bvals value) (stop.val - max start.val j.val) ⦄ := by
  unfold chain_loop0
  split
  · step as ⟨adrs, ha⟩
    step as ⟨next, hnext⟩
    simp only [primitives.ct_barrier, bind_ok]
    step as ⟨deltaStart, hDeltaStart⟩
    step as ⟨beforeStart, hBeforeStart, _⟩
    step as ⟨deltaEnd, hDeltaEnd⟩
    step as ⟨beforeEnd, hBeforeEnd, _⟩
    step as ⟨complement, hComplement, _⟩
    step as ⟨both, hBoth, _⟩
    step as ⟨active, hActive⟩
    step as ⟨mask, hMask⟩
    let takeStep := decide (start.val ≤ j.val ∧ j.val < stop.val)
    have hm : mask = if takeStep then 255#u8 else 0#u8 := by
      rw [hMask, hActive, UScalar.eq_of_val_eq hBoth, UScalar.eq_of_val_eq hComplement,
        mask_spec beforeStart beforeEnd (j.val < start.val) (j.val < stop.val)
          (before_bit j start beforeStart hj hs (by rwa [hDeltaStart] at hBeforeStart))
          (before_bit j stop beforeEnd hj he (by rwa [hDeltaEnd] at hBeforeEnd))]
      simp [takeStep]
    rw [hm]
    step with select_spec value next takeStep (by omega) as ⟨value', hl', hv⟩
    step
    step
    step as ⟨j', hj'⟩
    have hj₁ : j'.val ≤ 15 := by scalar_tac
    step with chain_loop_spec pkSeed base keyPair index start stop value' j' hn (hl'.trans hl)
      hs he hj₁ as ⟨out, hout, hchain⟩
    refine ⟨hout.trans hl', ?_⟩
    rw [hchain, hj', hv, hl, hnext, ha]
    simpa [takeStep, WOTS_HASH] using
      chain_interval_step (bvals pkSeed) base.spec keyPair.val index.val start.val stop.val j.val (bvals value)
  · have hcount : stop.val - max start.val j.val = 0 := by
      have hh : 15 ≤ j.val := by scalar_tac
      omega
    simp [WP.spec_ok, hcount, Fips205.chain]
termination_by 15 - j.val
decreasing_by scalar_decr_tac

/-- The full masked scan computes exactly the requested WOTS+ chain interval. -/
@[step] theorem chain_spec (pkSeed : Slice U8) (base : TreeAddress) (keyPair i start stop : U32)
    (value : Slice U8) (hn : pkSeed.length ≤ 32) (hl : value.length = pkSeed.length)
    (hs : start.val ≤ 15) (he : stop.val ≤ 15) :
    chain pkSeed base keyPair i start stop value ⦃ out =>
      out.length = value.length ∧ bvals out =
        Fips205.chain (bvals pkSeed) base.spec keyPair.val i.val start.val (bvals value)
          (stop.val - start.val) ⦄ := by
  simpa [chain] using chain_loop_spec pkSeed base keyPair i start stop value 0#u32 hn hl hs he (by simp)

@[step] theorem wots_sk_spec (skSeed pkSeed : Slice U8) (base : TreeAddress) (keyPair i : U32)
    (hn : pkSeed.length ≤ 32) :
    wots_sk skSeed pkSeed base keyPair i ⦃ out =>
      nodeBytes pkSeed.length out = Fips205.wotsSk (bvals skSeed) (bvals pkSeed)
        base.spec keyPair.val i.val ⦄ := by
  unfold wots_sk Fips205.wotsSk
  step*
  simpa [a_post, WOTS_PRF] using out_post

@[step] theorem fors_sk_gen_spec (skSeed pkSeed : Slice U8) (base : TreeAddress) (keyPair i : U32)
    (hn : pkSeed.length ≤ 32) :
    fors_sk_gen skSeed pkSeed base keyPair i ⦃ out =>
      nodeBytes pkSeed.length out = Fips205.forsSkGen (bvals skSeed) (bvals pkSeed)
        base.spec keyPair.val i.val ⦄ := by
  unfold fors_sk_gen Fips205.forsSkGen
  step*
  simpa [a_post, FORS_PRF] using out_post

end qum.slhdsa.tree
