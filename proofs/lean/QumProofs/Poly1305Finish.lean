import QumProofs.Poly1305
import QumProofs.Rfc8439Mac
open Aeneas Aeneas.Std Result

namespace qum.poly1305

@[step] theorem load_spec (s : Slice U8) (hn : s.length ≤ 16) :
    load s ⦃ v => v.val = RFC8439.le (bvals s) ⦄ := by
  unfold load core.array.TryFromSharedArraySlice.try_from
  split
  · simp only [bind_ok, WP.spec_ok]
    change (BitVec.fromLEBytes _).toNat = _
    rw [RFC8439.le_fromLEBytes]
    simp only [Array.from_val, List.map_map]
    rfl
  simp only [bind_ok]
  simp only [lift, Array.to_slice_mut, bind_ok, primitives.wipe_bytes]
  step with copy_bytes_spec (Array.repeat 16#usize 0#u8).to_slice 0#usize s (by simpa using hn) as ⟨dst, hd⟩
  have hdst : dst.val = s.val ++ List.replicate (16-s.length) 0#u8 := by
    rw [hd, setSlice_eq _ _ _ (by simpa using hn)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    congr 1
    simp only [Array.val_to_slice, Array.repeat_val, List.drop_replicate, Slice.length]
    rfl
  have hl : dst.val.length = 16 := by rw [hdst]; simp [Slice.length] at *; omega
  change (BitVec.fromLEBytes _).toNat = _
  rw [RFC8439.le_fromLEBytes]
  simp only [Array.from_slice_val (Array.repeat 16#usize 0#u8) dst hl, hdst, List.map_append,
    List.map_replicate, List.map_map, RFC8439.le_append]
  change RFC8439.le (bvals s) + _ * RFC8439.le (List.replicate _ 0) = _
  simp [RFC8439.le_zeros]

theorem finish_spec (h : Limbs) (s : U128) (hh : Bounded h) :
    finish h s ⦃ t => abytes t = RFC8439.putLE 16 (intval h % p + s.val) ⦄ := by
  obtain ⟨ha,hb,hc⟩ := hh
  unfold finish
  simp only [wide.add128, show wide.wrapping_add128 =
    (fun a b => lift (core.num.U128.wrapping_add a b)) by rfl]
  step*
  have ea : a.val = limb h 0 := by simp [a_post, i_post, limb]
  have eb : b.val = limb h 1 := by simp [b_post, i1_post, limb]
  have ec : c.val = limb h 2 := by simp [c_post, i2_post, limb]
  rw [← ea] at ha
  rw [← eb] at hb
  rw [← ec] at hc
  have hv : intval h = value a.val b.val c.val := by rw [ea, eb, ec]; rfl
  have hlim : intval h < 2*p := by rw [hv]; dsimp [value, radix, top, p] at *; omega
  have hcarry : carry.val = (intval h+5) / 2^130 := by
    rw [carry_post, i7_post, i6_post, i5_post, i4_post, i3_post, hv]
    simp [value, radix, Nat.shiftRight_eq_div_pow]; omega
  have hlo : low.val = intval h % 2^128 := by
    simp [low_post, i10_post, i9_post, i11_post, Nat.shiftLeft_eq, U128.size, U128.numBits, hv, value, radix]
    omega
  have hout : i13.val = (intval h % p + s.val) % 2^128 := by
    simp only [i13_post, i12_post, core.num.U128.wrapping_add_val_eq, hlo]
    by_cases hge : p ≤ intval h
    · have h1 : carry = 1#u128 := UScalar.eq_of_val_eq (by simp; dsimp [p] at *; omega)
      have h5 : correction.val = 5 := by rw [correction_post, i8_post, h1]; rfl
      rw [h5]; simp [U128.size, U128.numBits, p] at *; omega
    · have h0 : carry = 0#u128 := UScalar.eq_of_val_eq (by simp; dsimp [p] at *; omega)
      have hz : correction.val = 0 := by rw [correction_post, i8_post, h0]; rfl
      rw [hz, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)]
      simp [U128.size, U128.numBits]
  have et : abytes (core.num.U128.to_le_bytes i13) = RFC8439.putLE 16 i13.val := by
    simp only [abytes, core.num.U128.to_le_bytes, Array.from_val, List.map_map]
    exact RFC8439.serialize_le 16 i13.bv
  rw [et, hout]; exact RFC8439.putLE_mod 16 _

end qum.poly1305
