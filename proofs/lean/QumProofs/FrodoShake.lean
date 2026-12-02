import QumProofs.KeccakParts

open Aeneas Aeneas.Std Result

namespace qum.keccak

local notation "prefix256" => Parts.absorbPrefix 136#usize (by decide)

private theorem bytes32 (msg : List Nat) :
    Fips202.shake256 msg 32 = Fips202.rateBytes (Fips202.absorb 136 31 msg) 32 := by
  rw [Fips202.shake256, spec_sponge_fold]
  rfl

/-- The final salted hash absorbs the ciphertext and selected key as one
    SHAKE256 message, including when the ciphertext ends at a rate boundary. -/
theorem shake256_two_parts_spec (p s : Slice U8) (out : Array U8 32#usize) :
    shake256_two_parts p s out ⦃ dst =>
      abytes dst = Fips202.shake256 (bvals p ++ bvals s) 32 ⦄ := by
  unfold shake256_two_parts
  let initial := Array.repeat 25#usize 0#u64
  let empty := Array.repeat 136#usize 0#u8
  step with Parts.absorb_part_spec (r := 136#usize) (by decide) (by decide)
    initial empty 0#usize p [] (by decide) (by decide) (by simp [empty, abytes_repeat])
    as ⟨u1, s1, b1, hU1, hu1, hs1, hb1⟩
  step with Parts.absorb_part_spec (r := 136#usize) (by decide) (by decide)
    s1 b1 u1 s _ hU1 hu1 hb1 as ⟨u2, s2, b2, hU2, hu2, hs2, hb2⟩
  let msg := bvals p ++ bvals s
  have hInitial : lanes initial = _root_.Array.replicate 25 0 := by
    simp [initial, lanes, Array.repeat_val, word]
    rfl
  let pending := (prefix256 (lanes s1) ((prefix256 (lanes initial) ([] ++ bvals p)).2 ++ bvals s)).2
  have he : prefix256 (_root_.Array.replicate 25 0) msg = (lanes s2, pending) := by
    rw [← hInitial, show msg = bvals p ++ bvals s by rfl,
      Parts.absorbPrefix_append (r := 136#usize) (by decide), ← List.nil_append (bvals p), ← hs1, hs2]
  have hUsed : u2.val = pending.length := hU2
  step as ⟨b3, hb3⟩
  step as ⟨last, hLast⟩
  step as ⟨marked, hMark, _⟩
  step as ⟨b4, hb4⟩
  step as ⟨block, hBlock⟩
  have hd : block.length = 136 := by rw [hBlock]; simp
  have hbytes : bvals block = pending ++ pad (136-pending.length) 31 := by
    rw [hBlock, bvals_to_slice, hb4,
      show abytes (b3.set 135#usize marked) = (abytes b3).set 135 marked.val by
        simp [abytes, Array.set_val_eq, List.map_set],
      hMark, UScalar.val_or]
    have hl : last.val = (abytes b3)[135]! := by
      rw [hLast, abytes, getElem!_pos _ _ (by simp), List.getElem_map]
    have hm : abytes b3 = (abytes b2).set u2.val 31 := by
      rw [hb3]; simp [abytes, Array.set_val_eq, List.map_set]
    rw [hl, hm, hb2, hUsed]
    exact Parts.finalize_buffer (r := 136#usize) 31 pending (by change pending.length < 136; omega)
  step with block_spec s2 block (by omega) (pending ++ pad (136-pending.length) 31) 136 0 hd
    (by simp [hbytes]) as ⟨state, hState⟩
  have hAbsorb := hState.trans (Parts.absorbPrefix_finish (r := 136#usize)
    (by decide) 31 msg (lanes s2) pending he)
  step
  step
  step as ⟨dst, back, hDst, hBack⟩
  have hL : dst.length = 32 := by rw [Slice.length, hDst, Array.length_eq]; rfl
  step with squeeze_block_spec state dst (by omega) as ⟨result, hResult, hSqueeze⟩
  simp only [primitives.wipe_lanes, bind_ok, WP.spec_ok]
  rw [hBack, abytes_from_slice _ _ (hResult.trans hL : result.val.length = (32#usize).val),
    hSqueeze, hL, hAbsorb, bytes32]
  rfl

theorem shake256_absorb_spec (input : Slice U8) :
    shake256_absorb (Array.repeat 25#usize 0#u64) input ⦃ state =>
      lanes state = Fips202.absorb 136 31 (bvals input) ⦄ :=
  absorb_spec input 136#usize 31#u8 (by decide) (by decide)

/-- One streamed block yields the current 136 rate bytes and advances the
    state exactly once. -/
theorem shake256_read_block_spec (state : State) (dst : Array U8 136#usize) :
    shake256_read_block state dst ⦃ next block =>
      lanes next = Fips202.keccakF1600 (lanes state) ∧
      abytes block = Fips202.rateBytes (lanes state) 136 ⦄ := by
  unfold shake256_read_block
  step as ⟨slice, back, hs, hBack⟩
  have hLen : slice.length = 136 := by rw [Slice.length, hs, Array.length_eq]; rfl
  step with squeeze_block_spec state slice (by omega) as ⟨out, ho, hOut⟩
  step with keccak_f1600_spec state as ⟨next, hNext⟩
  refine ⟨hNext, ?_⟩
  rw [hBack, abytes_from_slice _ _ (ho.trans hLen : out.val.length = (136#usize).val), hOut, hLen]

/-- State used to emit block `k`, starting with the absorbed state. -/
def shake256Block (initial : Fips202.State) : Nat → Fips202.State
  | 0 => initial
  | k + 1 => Fips202.keccakF1600 (shake256Block initial k)

private theorem shake256Block_shift (s : Fips202.State) (k : Nat) :
    shake256Block (Fips202.keccakF1600 s) k = shake256Block s (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shake256Block, ih]

private def squeeze256 (s : Fips202.State) (remaining : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => Fips202.rateBytes s (min 136 remaining) ++
      squeeze256 (Fips202.keccakF1600 s) (remaining-136) k

private theorem squeeze256_fold (s : Fips202.State) (pre : List Nat) (n i k : Nat) :
    ((List.range' i k).foldl (squeezeStep 136 n) (s, pre)).2 =
      pre ++ squeeze256 (if i > 0 then Fips202.keccakF1600 s else s) (n-i*136) k := by
  induction k generalizing s pre i with
  | zero => simp [squeeze256]
  | succ k ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    simp only [squeezeStep, show i+1 > 0 by omega, ite_true, squeeze256, ← List.append_assoc]
    rw [show n-(i+1)*136 = n-i*136-136 by omega]

private theorem shake256_squeeze (msg : List Nat) (n : Nat) :
    Fips202.shake256 msg n = squeeze256 (Fips202.absorb 136 31 msg) n ((n+135)/136) := by
  rw [Fips202.shake256, spec_sponge_fold, squeeze256_fold]
  rfl

private theorem squeeze256_byte (s : Fips202.State) (n k i : Nat)
    (hn : n ≤ k*136) (hi : i < n) :
    (squeeze256 s n k)[i]! = (Fips202.rateBytes (shake256Block s (i/136)) 136)[i%136]! := by
  induction k generalizing s n i with
  | zero => omega
  | succ k ih =>
    have hLen : (Fips202.rateBytes s (min 136 n)).length = min 136 n := by simp [Fips202.rateBytes]
    rw [squeeze256]
    by_cases hb : i < 136
    · rw [getElem!_append_left' _ _ _ (by rw [hLen]; omega),
        Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, shake256Block]
      simp [Fips202.rateBytes, getElem!_pos, hb, hi]
    · rw [getElem!_append_right' _ _ _ (by rw [hLen]; omega),
        hLen, Nat.min_eq_left (by omega), ih _ _ _ (by omega) (by omega), shake256Block_shift]
      rw [show (i-136)/136+1 = i/136 by omega, show (i-136)%136 = i%136 by omega]

/-- Every byte of the one-shot FIPS 202 output comes from the corresponding
    full streamed block, including bytes in the final partial block. -/
theorem shake256_byte (msg : List Nat) (n i : Nat) (hi : i < n) :
    (Fips202.shake256 msg n)[i]! =
      (Fips202.rateBytes (shake256Block (Fips202.absorb 136 31 msg) (i/136)) 136)[i%136]! := by
  rw [shake256_squeeze]
  exact squeeze256_byte _ _ _ _ (by omega) hi

end qum.keccak
