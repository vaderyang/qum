import QumProofs.KeccakState
import QumProofs.Sampling
open Aeneas Aeneas.Std Result

namespace qum.keccak

def byteAt (a : Fips202.State) (i : Nat) : Nat :=
  ((a[i/8]! >>> (8*(i%8)).toUInt64) &&& 255).toNat

theorem byteAt_word (a : State) (i : Nat) (h : i / 8 < a.val.length) :
    byteAt (lanes a) i = (a.val[i / 8].val >>> (8 * (i % 8))) % 256 := by
  unfold byteAt
  rw [lane_get _ _ h, UInt64.toNat_and, UInt64.toNat_shiftRight]
  change (_ >>> ((8 * (i % 8)) % (2^64) % 64)) &&& (2^8-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, show (8*(i%8)) % (2^64) = 8*(i%8) by apply Nat.mod_eq_of_lt; omega,
    show (8*(i%8)) % 64 = 8*(i%8) by apply Nat.mod_eq_of_lt; omega]
  rfl

private theorem squeeze_loop_spec (a : State) (out : Slice U8) (i : Usize)
    (hlen : out.length ≤ 200) (hi : i.val ≤ out.length)
    (hp : ∀ k < i.val, (bvals out)[k]! = byteAt (lanes a) k) :
    squeeze_block_loop a out i ⦃ s => s.length = out.length ∧
      ∀ k < s.length, (bvals s)[k]! = byteAt (lanes a) k ⦄ := by
  unfold squeeze_block_loop
  dsimp only
  split
  · rename_i hlt
    have h : i.val < out.val.length := by scalar_tac
    have hb : i.val / 8 < a.val.length := by rw [Array.length_eq]; scalar_tac
    step*
    case hp =>
      intro k hk
      have hk' : k < out.val.length := by omega
      rw [s_post, bvals, Slice.set_val_eq, List.map_set, getElem!_pos _ k (by simpa using hk')]
      by_cases he : k = i.val
      · subst k
        rw [List.getElem_set_self, byteAt_word _ _ hb, i7_post]
        change i6.val % 256 = _
        rw [i6_post, i5_post, i4_post, i3_post]
        simp only [i2_post]
      · rw [List.getElem_set_ne (by omega)]
        simpa [bvals, List.getElem?_eq_getElem hk'] using hp k (by omega)
  · rename_i hge
    simp only [WP.spec_ok]
    have he : i.val = out.length := by scalar_tac
    exact ⟨trivial, by simpa [he] using hp⟩
termination_by out.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem squeeze_block_spec (a : State) (out : Slice U8) (hlen : out.length ≤ 200) :
    squeeze_block a out ⦃ s => s.length = out.length ∧
      bvals s = Fips202.rateBytes (lanes a) out.length ⦄ := by
  unfold squeeze_block
  step with squeeze_loop_spec a out 0#usize hlen (by simp) (by simp) as ⟨s, hs, hb⟩
  refine ⟨hs, List.ext_getElem (by simp [Fips202.rateBytes, bvals_length, hs]) ?_⟩
  intro k hk hk'
  have hks : k < s.length := by simpa [bvals_length] using hk
  simpa only [getElem!_pos (bvals s) k hk, Fips202.rateBytes, List.getElem_map, List.getElem_range,
    byteAt] using hb k hks

def mixByte (byte : Nat → Nat) (a : Fips202.State) (i : Nat) :=
  a.set! (i/8) (a[i/8]! ^^^ ((byte i).toUInt64 <<< (8*(i%8)).toUInt64))

theorem absorb_bytes_spec (initial : State) (block : Slice U8) (i : Usize)
    (hlen : block.length ≤ 200) (hi : i.val ≤ block.length) :
    absorb_block_loop initial block i ⦃ out => lanes out =
      (List.range' i.val (block.length-i.val)).foldl (mixByte (fun k => (bvals block)[k]!)) (lanes initial) ⦄ := by
  unfold absorb_block_loop
  dsimp only
  split
  · rename_i hlt
    have h : i.val < block.val.length := by scalar_tac
    have hb : i.val / 8 < initial.val.length := by rw [Array.length_eq]; scalar_tac
    step*
    have shift : word i6 = (bvals block)[i.val]!.toUInt64 <<< (8*(i.val%8)).toUInt64 := by
      apply UInt64.toNat_inj.mp
      change i6.val = _
      rw [UInt64.toNat_shiftLeft, bvals_get _ _ h, ← i2_post, i6_post, i3_post,
        U8.cast_U64_val_eq, i5_post, i4_post]
      change _ = (i2.val % (2^64)) <<< (8*(i.val%8) % (2^64) % 64) % (2^64)
      have small : i2.val < 256 := by scalar_tac
      rw [show i2.val % (2^64) = i2.val by apply Nat.mod_eq_of_lt; omega,
        show (8*(i.val%8)) % (2^64) = 8*(i.val%8) by apply Nat.mod_eq_of_lt; omega,
        show (8*(i.val%8)) % 64 = 8*(i.val%8) by apply Nat.mod_eq_of_lt; omega]
      simp [U64.size, U64.numBits, UScalarTy.numBits]
    have w : word i9 = word i8 ^^^ word i6 := congrArg UInt64.ofBitVec i9_post1
    have update : lanes a = mixByte (fun k => (bvals block)[k]!) (lanes initial) i.val := by
      rw [a_post, lanes_set, mixByte, i7_post, lane_get _ _ hb, w, shift, i8_post]
      simp only [i7_post]
    rw [out_post, update, show block.length - i.val = (block.length - i10.val) + 1 by scalar_tac,
      List.range'_succ, List.foldl_cons, i10_post]
  · rename_i hge
    simp [show block.length - i.val = 0 by scalar_tac]
termination_by block.length - i.val
decreasing_by scalar_decr_tac

end qum.keccak
