import Qum.Funs
import QumProofs.FrodoSpec

open Aeneas Aeneas.Std Result

namespace qum.frodokem

local notation "q" => FrodoSpec.q

@[step] theorem mac_spec (sum a b : U16) :
    mac sum a b ⦃ r => r.val = (sum.val + a.val * b.val) % q ⦄ := by
  unfold mac
  simp [lift, bind_ok, WP.spec_ok, core.num.U16.wrapping_add_val_eq,
    core.num.U16.wrapping_mul_val_eq, FrodoSpec.q, U16.size, U16.numBits, UScalarTy.numBits,
    Nat.add_mod_mod]

/-- The running coefficient is a residue of the mathematical prefix sum. -/
theorem dot_row_loop_spec (a b : Array U16 1344#usize) (sum : U16) (j : Usize)
    (hj : j.val ≤ FrodoSpec.n)
    (hSum : sum.val = FrodoSpec.dotPrefix (fun k => a.val[k]!.val)
      (fun k => b.val[k]!.val) j.val % q) :
    dot_row_loop a b sum j ⦃ r => r.val = FrodoSpec.dotPrefix
      (fun k => a.val[k]!.val) (fun k => b.val[k]!.val) FrodoSpec.n % q ⦄ := by
  have hN : N.val = 1344 := by simp [N]
  have hn : FrodoSpec.n = 1344 := rfl
  unfold dot_row_loop
  split
  · rename_i hlt
    have hjn : j.val < 1344 := by
      have : j.val < N.val := hlt
      omega
    have hja : j.val < a.val.length := by simpa
    have hjb : j.val < b.val.length := by simpa
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with mac_spec as ⟨next, hNext⟩
    step as ⟨k, hk⟩
    step with dot_row_loop_spec a b next k (by omega) (by
      rw [hNext, hSum, hk, FrodoSpec.dotPrefix, Nat.mod_add_mod,
        getElem!_pos a.val _ hja, getElem!_pos b.val _ hjb, hx, hy])
    exact r_post
  · rename_i hge
    have h : j.val = FrodoSpec.n := by
      have : ¬j.val < N.val := hge
      omega
    simp [hSum, h]
termination_by FrodoSpec.n - j.val
decreasing_by scalar_decr_tac

theorem dot_row_spec (a b : Array U16 1344#usize) :
    dot_row a b ⦃ r => r.val = FrodoSpec.dotPrefix
      (fun k => a.val[k]!.val) (fun k => b.val[k]!.val) FrodoSpec.n % q ⦄ :=
  dot_row_loop_spec a b 0#u16 0#usize (by decide) rfl

/-- One row update preserves the existing prefix and adds one product at
    each of the remaining columns. -/
theorem add_scaled_row_loop_spec {c : Usize} (out row : Array U16 c) (factor : U16)
    (j : Usize) :
    add_scaled_row_loop out row factor j ⦃ r => ∀ k < c.val, r.val[k]!.val =
      if j.val ≤ k then (out.val[k]!.val + row.val[k]!.val * factor.val) % q
      else out.val[k]!.val ⦄ := by
  unfold add_scaled_row_loop
  split
  · have hOut : j.val < out.val.length := by scalar_tac
    have hRow : j.val < row.val.length := by scalar_tac
    step as ⟨s, hs⟩
    step as ⟨a, ha⟩
    step with mac_spec as ⟨x, hx⟩
    step as ⟨updated, hUpdated⟩
    step as ⟨next, hNext⟩
    step with add_scaled_row_loop_spec updated row factor next as ⟨r, hr⟩
    rename_i k hk
    rw [hr k hk, hNext, hUpdated, Array.set_val_eq]
    have hko : k < out.val.length := by simpa
    rw [getElem!_pos (out.val.set j.val x) k (by simpa using hko)]
    by_cases h : k = j.val
    · subst k
      rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem_set_self,
        hx, getElem!_pos out.val _ hOut, getElem!_pos row.val _ hRow, hs, ha]
    · rw [List.getElem_set_ne (Ne.symm h), ← getElem!_pos out.val _ hko]
      simp only [show j.val + 1 ≤ k ↔ j.val ≤ k by omega]
  · simp only [WP.spec_ok]
    intro k hk
    rw [ite_eq_right (by scalar_tac)]
termination_by c.val - j.val
decreasing_by scalar_decr_tac

theorem add_scaled_row_spec {c : Usize} (out row : Array U16 c) (factor : U16) :
    add_scaled_row out row factor ⦃ r => ∀ k < c.val, r.val[k]!.val =
      (out.val[k]!.val + row.val[k]!.val * factor.val) % q ⦄ := by
  simpa using add_scaled_row_loop_spec out row factor 0#usize

theorem encode_nibble_spec (x : U8) :
    encode_nibble x ⦃ y => y.val = FrodoSpec.encodeNibble x.val ⦄ := by
  unfold encode_nibble
  step*
  rw [y_post, i1_post, U8.cast_U16_val_eq, i_post, UScalar.val_and, Nat.shiftLeft_eq]
  rw [show (15#u8).val = 2^4-1 by decide,
    show U16.size = 65536 by simp [U16.size, U16.numBits, UScalarTy.numBits]]
  change ((x.val &&& (2^4-1)) * 4096) % 65536 = (x.val % 16) * 4096
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem decode_nibble_spec (x : U16) :
    decode_nibble x ⦃ y => y.val = FrodoSpec.decodeNibble x.val ⦄ := by
  unfold decode_nibble
  step*
  simp only [UScalar.cast_val_eq, i3_post, i2_post, i1_post, i_post,
    UScalar.val_and, Nat.shiftRight_eq_div_pow, FrodoSpec.decodeNibble, UScalarTy.numBits]
  have hx : x.val < 65536 := x.hBounds
  rw [Nat.mod_eq_of_lt (show x.val < 2^32 by omega), show (15#u32).val = 2^4-1 by decide]
  change ((((x.val + 2048) / 4096) &&& (2^4-1)) % 256) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem decode_encode_nibble (x : Nat) :
    FrodoSpec.decodeNibble (FrodoSpec.encodeNibble x) = x % 16 := by
  unfold FrodoSpec.decodeNibble FrodoSpec.encodeNibble
  omega

end qum.frodokem
