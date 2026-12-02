import QumProofs.MldsaNtt
import QumProofs.Sampling

open Aeneas Aeneas.Std Result

namespace qum.mldsa.codec

open arith (Coefficients Canonical toPoly)

private def chunk (word start len : Nat) : Nat :=
  word / 2^start % 2^len

private theorem chunk_lt (w p n : Nat) : chunk w p n < 2^n :=
  Nat.mod_lt _ (by positivity)

private theorem chunk_lower (w p n m : Nat) (hm : m ≤ n) :
    chunk w p n % 2^m = chunk w p m := by
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm)

private theorem chunk_shift (w p a b : Nat) :
    chunk w p (a+b) / 2^a = chunk w (p+a) b := by
  unfold chunk
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

private theorem chunk_combine (w p a b : Nat) :
    chunk w p (a+b) = chunk w p a + chunk w (p+a) b * 2^a := by
  conv_lhs => rw [← Nat.mod_add_div (chunk w p (a+b)) (2^a)]
  rw [chunk_lower _ _ _ _ (by omega), chunk_shift, Nat.mul_comm]

private def packWord (width : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x acc => x + (acc <<< width)) 0

private theorem chunk_word (width : Nat) (xs : List Nat) (i : Nat)
    (hi : i < xs.length) (hx : ∀ x ∈ xs, x < 2^width) :
    chunk (packWord width xs) (width*i) width = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hlt := hx x (by simp)
    cases i with
    | zero =>
      simp only [packWord, List.foldr_cons, Nat.shiftLeft_eq, Nat.mul_zero, chunk, pow_zero,
        Nat.div_one, List.getElem_cons_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    | succ i =>
      have hword : packWord width (x::xs) = x + packWord width xs * 2^width := by
        simp [packWord, Nat.shiftLeft_eq]
      simp only [hword, Nat.mul_succ, chunk, pow_add]
      rw [Nat.mul_comm (2^(width*i)), ← Nat.div_div_eq_div_mul,
        show packWord width xs * 2^width = 2^width * packWord width xs by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
      exact ih i (by simpa using hi) (fun v hv => hx v (by simp [hv]))

private def intField (signed : Bool) (upper : Int) (x : Nat) : Int :=
  if signed then upper - Fips204.centeredMod Fips204.q x else x

private def fields (signed : Bool) (upper : Int) (a : Coefficients) : List Nat :=
  a.val.map (fun x => (intField signed upper x.val).toNat)

private theorem field_spec (signed : Bool) (upper : I32) (a : Coefficients) (i : Usize)
    (hi : i.val < 256) (hCan : Canonical a) (width : Nat) (hw : width ≤ 20)
    (hfield : ∀ x ∈ a.val, 0 ≤ intField signed upper.val x.val ∧ intField signed upper.val x.val < (2^width : Nat)) :
    (if signed then do
      let v ← Array.index_usize a i
      let c ← arith.centered v
      let d ← upper - c
      ok (IScalar.hcast .U32 d)
    else Array.index_usize a i) ⦃ v =>
      v.val = (fields signed upper.val a)[i.val]! ∧ v.val < 2^width ⦄ := by
  have hb : i.val < a.val.length := by simpa using hi
  have h : (fields signed upper.val a)[i.val]! = (intField signed upper.val a.val[i.val].val).toNat := by
    unfold fields
    rw [getElem!_pos _ _ (by simpa using hb), List.getElem_map]
  have hX := hfield _ (List.getElem_mem hb)
  have hPow : 2^width ≤ (2^20 : Nat) := Nat.pow_le_pow_right (by decide) hw
  cases signed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨x,hx⟩
    rw [hx, h]
    simp [intField] at hX ⊢
    exact_mod_cast hX
  · simp only [↓reduceIte]
    step as ⟨x,hx⟩
    have hq : x.val < Fips204.q := by rw [hx]; exact hCan _ (List.getElem_mem hb)
    step with arith.centered_spec x hq as ⟨c,hc⟩
    have hD : 0 ≤ upper.val - c.val ∧ upper.val - c.val < (2^width : Nat) := by
      simpa [intField, hc, hx] using hX
    step as ⟨d,hd⟩
    simp only [IScalar.hcast_val_eq]
    have hn : d.val.toNat < 2^width := by omega
    rw [Int.emod_eq_of_lt (by omega) (by simp [U32.size, U32.numBits, UScalarTy.numBits]; omega)]
    rw [h, intField, ite_eq_left rfl, ← hx, ← hc, ← hd]
    exact ⟨rfl, hn⟩

private theorem pack_bytes (word : Nat) (out : Slice U8) (pending : U32)
    (bits pos : Usize) (hbits : bits.val < 28)
    (hpend : pending.val = chunk word (8*pos.val) bits.val)
    (hOut : ∀ k < pos.val, (bvals out)[k]! = chunk word (8*k) 8)
    (hlen : 8*pos.val + bits.val ≤ 8*out.length) :
    pack_loop0_loop0 out pending bits pos ⦃ dst acc n i =>
      dst.length = out.length ∧ n.val < 8 ∧ 8*i.val+n.val = 8*pos.val+bits.val ∧
      acc.val = chunk word (8*i.val) n.val ∧
      (∀ k < i.val, (bvals dst)[k]! = chunk word (8*k) 8) ⦄ := by
  unfold pack_loop0_loop0
  split
  · rename_i hge
    have hg : 8 ≤ bits.val := by scalar_tac
    have hpos : pos.val < out.length := by omega
    step as ⟨b,hb⟩
    step as ⟨dst,hdst⟩
    step as ⟨i,hi⟩
    step as ⟨p,hp,_⟩
    step as ⟨n,hn⟩
    have hdLen : dst.length = out.length := by rw [Slice.length, hdst, Slice.set_val_eq, List.length_set]
    have hP : p.val = chunk word (8*i.val) n.val := by
      rw [hp, Nat.shiftRight_eq_div_pow, hpend, show bits.val = 8+n.val by omega, chunk_shift]
      congr 1
      omega
    have hW : ∀ k < i.val, (bvals dst)[k]! = chunk word (8*k) 8 := by
      intro k hk
      rw [bvals, hdst, Slice.set_val_eq, List.map_set, qum.getElem!_set']
      by_cases he : k = pos.val
      · rw [ite_eq_left ⟨he, by simpa [Slice.length] using hpos⟩, he,
          hb, UScalar.cast_val_eq, hpend]
        exact chunk_lower _ _ _ _ hg
      · rw [ite_eq_right (by tauto)]
        exact hOut k (by omega)
    step with pack_bytes word dst p n i (by omega) hP hW (by omega)
      as ⟨res, acc, nn, ii, hl, hN, hI, hAcc, hRest⟩
    exact ⟨hl.trans hdLen, hN, by omega, hAcc, hRest⟩
  · rename_i hlt
    simp only [WP.spec_ok]
    exact ⟨rfl, by scalar_tac, rfl, hpend, hOut⟩
termination_by bits.val
decreasing_by scalar_decr_tac

private theorem pack_fields (poly : Coefficients) (width : Usize) (signed : Bool) (upper : I32)
    (out : Slice U8) (pending : U32) (bits pos i : Usize)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hCan : Canonical poly)
    (hfield : ∀ x ∈ poly.val, 0 ≤ intField signed upper.val x.val ∧
      intField signed upper.val x.val < (2^width.val : Nat))
    (hLen : out.length = 32*width.val) (hi : i.val ≤ 256) (hbits : bits.val < 8)
    (hpos : 8*pos.val + bits.val = width.val*i.val)
    (hpend : pending.val = chunk (packWord width.val (fields signed upper.val poly)) (8*pos.val) bits.val)
    (hOut : ∀ k < pos.val, (bvals out)[k]! =
      chunk (packWord width.val (fields signed upper.val poly)) (8*k) 8) :
    pack_loop0 poly width signed upper out pending bits pos i ⦃ dst =>
      dst.length = out.length ∧ ∀ k < dst.length, (bvals dst)[k]! =
        chunk (packWord width.val (fields signed upper.val poly)) (8*k) 8 ⦄ := by
  let f := fields signed upper.val poly
  let word := packWord width.val f
  unfold pack_loop0
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hi' : i.val < 256 := by scalar_tac
    step with field_spec signed upper poly i hi' hCan width.val hw.2 hfield
      as ⟨v, hv, hV⟩
    have hChunk : v.val = chunk word (8*pos.val + bits.val) width.val := by
      have hf : i.val < f.length := by simpa [f, fields] using hi'
      have hf' : ∀ x ∈ f, x < 2^width.val := by
        intro x hx
        obtain ⟨_,hm,rfl⟩ := List.mem_map.1 hx
        have hh := hfield _ hm
        omega
      rw [hpos, chunk_word _ _ _ hf hf', hv, getElem!_pos f i.val hf]
    step as ⟨shifted, hs, _⟩
    step as ⟨acc, ha, _⟩
    step as ⟨n, hn⟩
    have hS : shifted.val = v.val * 2^bits.val := by
      rw [hs, Nat.shiftLeft_eq]
      apply Nat.mod_eq_of_lt
      simp only [U32.size, U32.numBits, UScalarTy.numBits]
      have hh := Nat.mul_lt_mul_of_lt_of_le hV (Nat.le_refl (2^bits.val)) (by positivity)
      rw [← pow_add] at hh
      have hpow : 2^(width.val+bits.val) ≤ (2^32 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le hh hpow
    have hAcc : acc.val = chunk word (8*pos.val) n.val := by
      have ho := qum.or_shift_eq_add pending.val v.val bits.val
        (by rw [hpend]; exact chunk_lt _ _ _)
      rw [Nat.shiftLeft_eq] at ho
      rw [ha, UScalar.val_or, hS, ho, hpend, hChunk, hn, chunk_combine]
    have hBits : 8*pos.val + n.val = width.val*(i.val+1) := by rw [hn, Nat.mul_succ]; omega
    have hSize : 8*pos.val + n.val ≤ 8*out.length := by
      rw [hBits, hLen, show 8*(32*width.val) = width.val*256 by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    step with pack_bytes word out acc n pos (by omega) hAcc hOut hSize
      as ⟨res,new,rem,offset,hL,hRem,hPos,hNew,hW⟩
    step as ⟨j,hj⟩
    step with pack_fields poly width signed upper res new rem offset j hw hCan hfield
      (hL.trans hLen) (by omega) hRem (by rw [hj]; omega) hNew hW
      as ⟨dst,hD,hSpec⟩
    exact ⟨hD.trans hL, hSpec⟩
  · rename_i hge
    simp only [arith.N] at hge
    simp only [WP.spec_ok]
    have hI : i.val = 256 := by scalar_tac
    have hp : pos.val = out.length := by
      rw [hI, show width.val*256 = 8*(32*width.val) by ring, ← hLen] at hpos
      omega
    exact ⟨trivial, fun k hk => hOut k (by omega)⟩
termination_by 256 - i.val
decreasing_by scalar_decr_tac

private theorem pack_spec (poly : Coefficients) (width : Usize) (signed : Bool) (upper : I32)
    (out : Slice U8) (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hCan : Canonical poly)
    (hfield : ∀ x ∈ poly.val, 0 ≤ intField signed upper.val x.val ∧
      intField signed upper.val x.val < (2^width.val : Nat)) (hLen : out.length = 32*width.val) :
    pack poly width signed upper out ⦃ dst => dst.length = out.length ∧
      bvals dst = Fips204.intToBytes (32*width.val) (packWord width.val (fields signed upper.val poly)) ⦄ := by
  unfold pack
  step with pack_fields poly width signed upper out 0#u32 0#usize 0#usize 0#usize hw hCan hfield
    hLen (by decide) (by decide) (by simp) (by simp [chunk, Nat.mod_one]) (by simp)
    as ⟨dst, hl, hv⟩
  refine ⟨hl, List.ext_getElem (by simp [Fips204.intToBytes, bvals_length, hl, hLen]) ?_⟩
  intro k hk hk'
  rw [← getElem!_pos (bvals dst) _ hk, hv k (by simpa [bvals_length] using hk)]
  simp only [Fips204.intToBytes, List.getElem_map, List.getElem_range, Nat.shiftRight_eq_div_pow]
  rfl

/-- FIPS 204 Algorithm 16 packs unsigned coefficients. -/
theorem simple_bit_pack_spec (poly : Coefficients) (width : Usize) (out : Slice U8)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hCan : Canonical poly)
    (hfit : ∀ x ∈ poly.val, x.val < 2^width.val) (hLen : out.length = 32*width.val) :
    simple_bit_pack poly width out ⦃ dst =>
      dst.length = out.length ∧ bvals dst = Fips204.simpleBitPack width.val (toPoly poly) ⦄ := by
  unfold simple_bit_pack
  have hfit' : ∀ x ∈ poly.val, 0 ≤ intField false 0 x.val ∧ intField false 0 x.val < (2^width.val : Nat) := by
    intro x hx
    simp only [intField, Bool.false_eq_true, ↓reduceIte, Int.natCast_nonneg, true_and]
    exact_mod_cast hfit x hx
  simpa [intField, fields, Fips204.simpleBitPack, packWord, toPoly] using
    pack_spec poly width false 0#i32 out hw hCan hfit' hLen

/-- FIPS 204 Algorithm 17 packs the upper endpoint minus each centered coefficient. -/
theorem bit_pack_spec (poly : Coefficients) (width : Usize) (upper : I32) (out : Slice U8)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hCan : Canonical poly)
    (hfit : ∀ x ∈ poly.val, 0 ≤ upper.val - Fips204.centeredMod Fips204.q x.val ∧
      upper.val - Fips204.centeredMod Fips204.q x.val < (2^width.val : Nat))
    (hUpper : 0 ≤ upper.val) (hLen : out.length = 32*width.val) :
    bit_pack poly width upper out ⦃ dst =>
      dst.length = out.length ∧ bvals dst = Fips204.bitPack width.val upper.val.toNat (toPoly poly) ⦄ := by
  unfold bit_pack
  simpa [intField, fields, Fips204.bitPack, Fips204.simpleBitPack, packWord, toPoly,
    Int.toNat_of_nonneg hUpper, Function.comp_def] using
    pack_spec poly width true upper out hw hCan (by simpa [intField] using hfit) hLen

private theorem byte_word (xs : List Nat) : packWord 8 xs = Fips204.bytesToInt xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x + (packWord 8 xs <<< 8) = x + 256 * Fips204.bytesToInt xs
    rw [Nat.shiftLeft_eq, ih]
    ring

private theorem unpack_bytes (input : Slice U8) (width : Usize) (pending : U32)
    (bits pos : Usize) (offset : Nat) (hw : width.val ≤ 20)
    (hlen : offset+width.val ≤ 8*input.length) (hbits : bits.val < width.val+8)
    (hpos : 8*pos.val = offset+bits.val)
    (hpend : pending.val = chunk (Fips204.bytesToInt (bvals input)) offset bits.val) :
    unpack_loop0_loop0 input width pending bits pos ⦃ acc n i =>
      width.val ≤ n.val ∧ n.val < width.val+8 ∧ 8*i.val = offset+n.val ∧
      acc.val = chunk (Fips204.bytesToInt (bvals input)) offset n.val ⦄ := by
  let word := Fips204.bytesToInt (bvals input)
  unfold unpack_loop0_loop0
  split
  · rename_i hit
    have hlt : bits.val < width.val := hit
    have hp : pos.val < input.length := by omega
    step as ⟨b,hb⟩
    have hB : b.val < 256 := by scalar_tac
    step as ⟨v,hv⟩
    have hV : v.val = b.val := by rw [hv, U8.cast_U32_val_eq]
    have hbyte : v.val = chunk word (offset+bits.val) 8 := by
      have hpos' : pos.val < (bvals input).length := by simpa [bvals_length] using hp
      have hByte : ∀ y ∈ bvals input, y < 2^8 := by
        intro y hy
        rcases List.mem_map.1 hy with ⟨x,_,rfl⟩
        scalar_tac
      dsimp only [word]
      rw [← hpos, ← byte_word, chunk_word _ _ _ hpos' hByte, hV, hb,
        ← getElem!_pos (bvals input) _ hpos', bvals_get]
    step as ⟨shifted,hs,_⟩
    step as ⟨a,ha,_⟩
    step as ⟨n,hn⟩
    step as ⟨i,hi⟩
    have hS : shifted.val = v.val * 2^bits.val := by
      rw [hs, Nat.shiftLeft_eq]
      apply Nat.mod_eq_of_lt
      simp only [U32.size, U32.numBits, UScalarTy.numBits]
      have hh := Nat.mul_lt_mul_of_lt_of_le (show v.val < 2^8 by omega)
        (Nat.le_refl (2^bits.val)) (by positivity)
      rw [← pow_add] at hh
      have hpow : 2^(8+bits.val) ≤ (2^32 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le hh hpow
    have hA : a.val = chunk word offset n.val := by
      have ho := qum.or_shift_eq_add pending.val v.val bits.val
        (by rw [hpend]; exact chunk_lt _ _ _)
      rw [Nat.shiftLeft_eq] at ho
      rw [ha, UScalar.val_or, hS, ho, hn, chunk_combine, hpend, ← hbyte]
    step with unpack_bytes input width a n i offset hw hlen (by omega) (by omega) hA
      as ⟨acc,rem,index,hr,hl,hIndex,hSpec⟩
    exact ⟨hr,hl,hIndex,hSpec⟩
  · rename_i hge
    simp only [WP.spec_ok]
    exact ⟨by scalar_tac, hbits, hpos, hpend⟩
termination_by input.length - pos.val
decreasing_by scalar_decr_tac

private def unpackField (signed : Bool) (upper : Int) (x : Nat) : Nat :=
  if signed then Fips204.modQ (upper - (x : Int)) else x

private theorem unpack_field_spec (signed : Bool) (upper : I32) (v : U32)
    (hu : 0 ≤ upper.val ∧ upper.val ≤ 2^19) (hv : v.val < 2^20) :
    (if signed then do
      let r ← lift (UScalar.hcast .I32 v)
      let s ← upper - r
      arith.from_signed s
    else ok v) ⦃ x => x.val = unpackField signed upper.val v.val ⦄ := by
  cases signed
  · simp [unpackField]
  · simp only [↓reduceIte]
    step as ⟨r,hr⟩
    have h : r.val = v.val := by
      rw [hr, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
    step as ⟨d,hd⟩
    step with arith.from_signed_spec d
      (by rw [hd, h]; simp [Fips204.q] <;> omega)
      (by rw [hd, h]; simp [Fips204.q] <;> omega) as ⟨x,hx,_⟩
    rw [hx, hd, h]
    rfl

private theorem unpack_fields (input : Slice U8) (width : Usize) (signed : Bool) (upper : I32)
    (out : Coefficients) (pending : U32) (bits pos : Usize) (mask : U32) (i : Usize)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hu : 0 ≤ upper.val ∧ upper.val ≤ 2^19)
    (hm : mask.val = 2^width.val-1) (hLen : input.length = 32*width.val) (hi : i.val ≤ 256)
    (hbits : bits.val < 8) (hpos : 8*pos.val = width.val*i.val+bits.val)
    (hpend : pending.val = chunk (Fips204.bytesToInt (bvals input)) (width.val*i.val) bits.val)
    (hOut : ∀ k < i.val, (toPoly out)[k]! =
      unpackField signed upper.val (chunk (Fips204.bytesToInt (bvals input)) (width.val*k) width.val)) :
    unpack_loop0 input width signed upper out pending bits pos mask i ⦃ dst =>
      ∀ k < 256, (toPoly dst)[k]! = unpackField signed upper.val
        (chunk (Fips204.bytesToInt (bvals input)) (width.val*k) width.val) ⦄ := by
  let word := Fips204.bytesToInt (bvals input)
  unfold unpack_loop0
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hi' : i.val < 256 := by scalar_tac
    have hInput : width.val*i.val + width.val ≤ 8*input.length := by
      rw [← Nat.mul_succ, hLen, show 8*(32*width.val) = width.val*256 by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    step with unpack_bytes input width pending bits pos (width.val*i.val) hw.2 hInput
      (by omega) hpos hpend as ⟨a,n,o,hN,hBits,hOff,hA⟩
    step as ⟨v,hv,_⟩
    have hV : v.val = chunk word (width.val*i.val) width.val := by
      rw [hv, UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, hA]
      exact chunk_lower _ _ _ _ hN
    have hV' : v.val < 2^20 := by
      rw [hV]
      exact lt_of_lt_of_le (chunk_lt _ _ _) (Nat.pow_le_pow_right (by decide) hw.2)
    step with unpack_field_spec signed upper v hu hV' as ⟨x,hx⟩
    step as ⟨dst,hd⟩
    step as ⟨acc,hAcc,_⟩
    step as ⟨rem,hRem⟩
    step as ⟨j,hj⟩
    have hNext : acc.val = chunk word (width.val*j.val) rem.val := by
      rw [hAcc, Nat.shiftRight_eq_div_pow, hA, show n.val = width.val+rem.val by omega, chunk_shift,
        hj, Nat.mul_succ]
    have hWrite : ∀ k < j.val, (toPoly dst)[k]! =
        unpackField signed upper.val (chunk word (width.val*k) width.val) := by
      intro k hk
      rw [hd, arith.poly_set]
      by_cases h : k = i.val
      · subst k
        rw [_root_.Array.getElem!_set!_self _ _ _ (by simpa), hx, hV]
      · rw [_root_.Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]
        exact hOut k (by omega)
    step with unpack_fields input width signed upper dst acc rem o mask j hw hu hm hLen
      (by omega) (by omega) (by rw [hj, Nat.mul_succ]; omega) hNext hWrite as ⟨res,hRes⟩
    exact hRes _ (by assumption)
  · rename_i hout
    simp only [arith.N] at hout
    simp only [WP.spec_ok]
    have hI : i.val = 256 := by scalar_tac
    simpa [hI] using hOut
termination_by 256 - i.val
decreasing_by scalar_decr_tac

private theorem unpack_spec (input : Slice U8) (width : Usize) (signed : Bool) (upper : I32)
    (out : Coefficients) (hw : 1 ≤ width.val ∧ width.val ≤ 20)
    (hu : 0 ≤ upper.val ∧ upper.val ≤ 2^19) (hLen : input.length = 32*width.val) :
    unpack input width signed upper out ⦃ dst =>
      ∀ k < 256, (toPoly dst)[k]! = unpackField signed upper.val
        (chunk (Fips204.bytesToInt (bvals input)) (width.val*k) width.val) ⦄ := by
  unfold unpack
  step as ⟨v,hv,_⟩
  have hp : v.val = 2^width.val := by
    rw [hv, Nat.shiftLeft_eq]
    simp only [Nat.one_mul, U32.size, U32.numBits, UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : width.val < 32)
  have hpos : 0 < v.val := by rw [hp]; positivity
  step as ⟨mask,hm⟩
  step with unpack_fields input width signed upper out 0#u32 0#usize 0#usize mask 0#usize
    hw hu (by rw [hm,hp]) hLen (by decide) (by decide) (by simp) (by simp [chunk, Nat.mod_one]) (by simp)
    as ⟨res,hRes⟩
  exact hRes _ (by assumption)

private theorem simple_get (width : Nat) (input : List Nat) (k : Nat) (hk : k < 256) :
    (Fips204.simpleBitUnpack width input)[k]! = chunk (Fips204.bytesToInt input) (width*k) width := by
  unfold Fips204.simpleBitUnpack
  rw [getElem!_pos _ _ (by simpa [Fips204.n] using hk), _root_.Array.getElem_map,
    List.getElem_toArray, List.getElem_range, Nat.shiftRight_eq_div_pow]
  rfl

private theorem unpack_result (dst : Coefficients) (ref : Fips204.Poly) (hSize : ref.size = 256)
    (h : ∀ k < 256, (toPoly dst)[k]! = ref[k]!) :
    toPoly dst = ref := by
  apply _root_.Array.ext
  · simp [hSize]
  · intro k hk hk'
    rw [← getElem!_pos (toPoly dst) k hk, ← getElem!_pos ref k hk']
    exact h _ (by simpa using hk)

/-- FIPS 204 Algorithm 18 unpacks exactly 256 unsigned coefficients. -/
theorem simple_bit_unpack_spec (input : Slice U8) (width : Usize) (out : Coefficients)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hLen : input.length = 32*width.val) :
    simple_bit_unpack input width out ⦃ dst =>
      toPoly dst = Fips204.simpleBitUnpack width.val (bvals input) ⦄ := by
  unfold simple_bit_unpack
  step with unpack_spec input width false 0#i32 out hw (by decide) hLen as ⟨dst,h⟩
  apply unpack_result
  · simp [Fips204.simpleBitUnpack,Fips204.n]
  · intro k hk
    rw [simple_get _ _ _ hk]
    exact h k hk

/-- FIPS 204 Algorithm 19 unpacks signed coefficients as canonical residues. -/
theorem bit_unpack_spec (input : Slice U8) (width : Usize) (upper : I32) (out : Coefficients)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (hu : 0 ≤ upper.val ∧ upper.val ≤ 2^19)
    (hLen : input.length = 32*width.val) :
    bit_unpack input width upper out ⦃ dst =>
      toPoly dst = Fips204.bitUnpack width.val upper.val.toNat (bvals input) ⦄ := by
  unfold bit_unpack
  step with unpack_spec input width true upper out hw hu hLen as ⟨dst,h⟩
  apply unpack_result
  · simp [Fips204.bitUnpack,Fips204.simpleBitUnpack,Fips204.n]
  · intro k hk
    have hs : k < (Fips204.simpleBitUnpack width.val (bvals input)).size := by
      simpa [Fips204.simpleBitUnpack,Fips204.n] using hk
    rw [h k hk, Fips204.bitUnpack, getElem!_pos _ k (by simpa using hs), _root_.Array.getElem_map,
      ← getElem!_pos _ k hs, simple_get _ _ _ hk]
    simp [unpackField, Int.toNat_of_nonneg hu.1]

end qum.mldsa.codec
