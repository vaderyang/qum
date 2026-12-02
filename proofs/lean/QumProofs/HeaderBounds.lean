import QumProofs.Envelope
open Aeneas Aeneas.Std Result

namespace qum.keys.wire

private def byteAt (s : Slice U8) (i : Nat) := s.val[i]!.val
def twoAt (s : Slice U8) (i : Nat) := 256*byteAt s i + byteAt s (i+1)
def fourAt (s : Slice U8) (i : Nat) :=
  256*(256*twoAt s i + byteAt s (i+2)) + byteAt s (i+3)

private theorem two_value (a b : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [a,b])).val = 256*a.val+b.val := by
  change (BitVec.fromLEBytes [b.bv,a.bv]).toNat = _
  rw [RFC8439.le_fromLEBytes]
  simp [RFC8439.le]; omega

private theorem four_value (a b c d : U8) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [a,b,c,d])).val =
      256*(256*(256*a.val+b.val)+c.val)+d.val := by
  change (BitVec.fromLEBytes [d.bv,c.bv,b.bv,a.bv]).toNat = _
  rw [RFC8439.le_fromLEBytes]
  simp [RFC8439.le]; omega

theorem two_at_spec (s : Slice U8) (off : Usize) (hi : off.val+2 ≤ s.length) :
    u16_at s off ⦃ n => n.val = twoAt s off.val ⦄ := by
  unfold u16_at
  step*
  simp only [two_value,twoAt,byteAt,i_post,i2_post,i1_post,getElem!_pos s.val off.val (by scalar_tac),getElem!_pos s.val (off.val+1) (by scalar_tac)]

theorem four_at_spec (s : Slice U8) (off : Usize) (hi : off.val+4 ≤ s.length) :
    u32_at s off ⦃ n => n.val = fourAt s off.val ⦄ := by
  unfold u32_at
  step*
  simp only [four_value,fourAt,twoAt,byteAt,i_post,i2_post,i4_post,i6_post,i1_post,i3_post,i5_post,getElem!_pos s.val off.val (by scalar_tac),getElem!_pos s.val (off.val+1) (by scalar_tac),getElem!_pos s.val (off.val+2) (by scalar_tac),getElem!_pos s.val (off.val+3) (by scalar_tac)]

end qum.keys.wire

namespace qum.envelope

/-- Any size returned to the allocating reader is exactly the advertised big-endian
    width, bounded by the suite hard cap and accompanied by an admitted recipient count. -/
theorem declared_header_bound (p : Slice U8) :
    declared_header_len p ⦃ r => match r with
      | .Ok n => p.length ≥ 14 ∧ keys.wire.twoAt p 4 = 1 ∧ 0 < keys.wire.twoAt p 10 ∧
          keys.wire.twoAt p 10 ≤ 32 ∧ n.val = keys.wire.fourAt p 6 ∧ 174 ≤ n.val ∧ n.val ≤ 65536
      | .Err e => e = .Format ⦄ := by
  unfold declared_header_len
  dsimp only
  split
  · simp only [WP.spec_ok]
  · have hp : 14 ≤ p.length := by scalar_tac
    step as ⟨s,_,_⟩
    simp only [lift,bind_ok]
    step with bytes_eq_spec s MAGIC.to_slice (by scalar_tac) as ⟨same,_⟩
    split
    · step with keys.wire.two_at_spec p 4#usize (by scalar_tac) as ⟨suite,hSuite⟩
      split
      · simp only [WP.spec_ok]
      · step with keys.wire.two_at_spec p 10#usize (by scalar_tac) as ⟨count,hCount⟩
        step with keys.wire.four_at_spec p 6#usize (by scalar_tac) as ⟨size,hSize⟩
        have suite1 : suite.val = 1 := by simpa using ‹¬ (suite != 1#u16) = true›
        have widen : (UScalar.cast .Usize size).val = size.val := by
          apply UScalar.cast_val_mod_pow_greater_numBits_eq
          cases System.Platform.numBits_eq <;> simp [*]
        have lo : (UScalar.cast .U32 174#usize).val = 174 := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq (h := by decide)
        have high : (UScalar.cast .U32 65536#usize).val = 65536 := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq (h := by decide)
        simp only [MAX_RECIPIENTS,PREAMBLE,MAX_HEADER]
        split_ifs <;> simp only [WP.spec_ok]
        simp only [UScalar.lt_equiv,gt_iff_lt,
          core.convert.num.FromUsizeU16.from_val_eq,lo,high] at *
        have hzero : count.val ≠ 0 := fun he => ‹count ≠ 0#u16› (UScalar.eq_of_val_eq he)
        simp only [←hSuite,←hCount,←hSize,suite1,widen]
        scalar_tac
    · simp only [WP.spec_ok]

private theorem contains_recipient_loop_total (rs : Slice keys.wire.PublicKey)
    (fp : Array U8 64#usize) (i : Usize) (found : Bool) :
    contains_recipient_loop rs fp i found ⦃ _ => True ⦄ := by
  unfold contains_recipient_loop
  dsimp only
  split
  · simp only [keys.wire.PublicKey.fingerprint, lift, bind_ok]
    step as ⟨_, _⟩
    step as ⟨same, _⟩
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;> step*
  · simp only [WP.spec_ok]
termination_by rs.length - i.val
decreasing_by all_goals scalar_decr_tac

private theorem encapsulation_len_bound (alg : keys.wire.Algorithm) :
    keys.wire.Algorithm.encapsulation_len alg ⦃ r => match r with
      | none => True
      | some n => n.val ≤ 1568 ⦄ := by
  cases alg <;> simp only [keys.wire.Algorithm.encapsulation_len, WP.spec_ok]
  · step*
  · simp only [mlkem1024.CT_LEN, mlkem1024.DU, mlkem1024.DV, mlkem1024.K, lift, bind_ok]
    step*

private def WriterBound : core.result.Result Usize Error → Prop
  | .Ok n => 174 ≤ n.val ∧ n.val ≤ 65536
  | .Err e => e = .InvalidKey

private theorem header_size_loop_bound (rs : Slice keys.wire.PublicKey) (count len i : Usize)
    (hc : count.val = rs.length) (hi : i.val ≤ count.val) (hl : 174 ≤ len.val) :
    header_size_loop rs count len i ⦃ r => WriterBound r ⦄ := by
  unfold header_size_loop
  split
  · simp only [MAX_HEADER]
    split <;> simp only [WP.spec_ok, WriterBound]
    exact ⟨hl, by scalar_tac⟩
  · rename_i hne
    have hlt : i.val < count.val := by
      have : i.val ≠ count.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    simp only [keys.wire.PublicKey.algorithm, keys.wire.PublicKey.fingerprint, lift, bind_ok]
    step as ⟨pk, _⟩
    step with encapsulation_len_bound pk.alg as ⟨width, hw⟩
    cases width with
    | none => simp [WP.spec_ok, WriterBound]
    | some n =>
      have hn : n.val ≤ 1568 := hw
      dsimp only
      split
      · simp [WP.spec_ok, WriterBound]
      · step as ⟨prev, _, _⟩
        unfold contains_recipient
        step with contains_recipient_loop_total prev pk.fp 0#usize false
        split
        · simp [WP.spec_ok, WriterBound]
        · step as ⟨desc, _⟩
          step as ⟨wrapped, _⟩
          step as ⟨stanza, _⟩
          have hsum := Usize.checked_add_bv_spec len stanza
          cases hnext : Usize.checked_add len stanza with
          | none => simp [WP.spec_ok, WriterBound]
          | some next =>
            simp only [hnext] at hsum ⊢
            have hsize := hsum.2.1
            step as ⟨j, _⟩
            step with header_size_loop_bound rs count next j hc (by scalar_tac) (by omega)
            assumption
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- The success value passed to `Vec::with_capacity` by `seal_header` fits the suite-1 cap.
    Length, role and duplicate-recipient failures return an error. -/
theorem header_size_bound (rs : Slice keys.wire.PublicKey) :
    header_size rs ⦃ r => match r with
      | .Ok n => 174 ≤ n.val ∧ n.val ≤ 65536
      | .Err e => e = .InvalidKey ⦄ := by
  change header_size rs ⦃ r => WriterBound r ⦄
  unfold header_size
  simp only [PREAMBLE]
  split
  · simp [WP.spec_ok, WriterBound]
  · split
    · simp [WP.spec_ok, WriterBound]
    · step as ⟨base, _⟩
      step as ⟨len, _⟩
      step with header_size_loop_bound rs rs.len len 0#usize (by rfl) (by scalar_tac) (by scalar_tac)
      assumption

end qum.envelope
