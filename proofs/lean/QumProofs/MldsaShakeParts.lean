import QumProofs.KeccakParts

open Aeneas Aeneas.Std Result

namespace qum.keccak

local notation "prefix256" => Parts.absorbPrefix 136#usize (by decide)

private theorem bytes64 (msg : List Nat) :
    Fips202.shake256 msg 64 = Fips202.rateBytes (Fips202.absorb 136 31 msg) 64 := by
  rw [Fips202.shake256, spec_sponge_fold]
  rfl

/-- Multipart SHAKE256 hashes the bytewise concatenation, including when a
    fragment ends exactly on a rate boundary. -/
theorem shake256_parts_spec (p c m : Slice U8) (out : Array U8 64#usize) :
    shake256_parts p c m out ⦃ dst =>
      abytes dst = Fips202.shake256 (bvals p ++ bvals c ++ bvals m) 64 ⦄ := by
  unfold shake256_parts
  let initial := Array.repeat 25#usize 0#u64
  let empty := Array.repeat 136#usize 0#u8
  step with Parts.absorb_part_spec (r := 136#usize) (by decide) (by decide) initial empty 0#usize p [] (by decide) (by decide)
    (by simp [empty, abytes_repeat]) as ⟨u1, s1, b1, hU1, hu1, hs1, hb1⟩
  step with Parts.absorb_part_spec (r := 136#usize) (by decide) (by decide) s1 b1 u1 c _ hU1 hu1 hb1 as ⟨u2, s2, b2, hU2, hu2, hs2, hb2⟩
  step with Parts.absorb_part_spec (r := 136#usize) (by decide) (by decide) s2 b2 u2 m _ hU2 hu2 hb2 as ⟨u3, s3, b3, hU3, hu3, hs3, hb3⟩
  let msg := bvals p ++ bvals c ++ bvals m
  have hInitial : lanes initial = _root_.Array.replicate 25 0 := by
    simp [initial, lanes, Array.repeat_val, word]
    rfl
  let pending := (prefix256 (lanes s2)
    ((prefix256 (lanes s1) ((prefix256 (lanes initial) ([] ++ bvals p)).2 ++ bvals c)).2 ++ bvals m)).2
  have he₁ : prefix256 (lanes initial) (bvals p ++ bvals c) =
      prefix256 (lanes s1) ((prefix256 (lanes initial) ([] ++ bvals p)).2 ++ bvals c) := by
    rw [Parts.absorbPrefix_append (r := 136#usize) (by decide) (lanes initial) (bvals p), hs1, List.nil_append]
  have he₂ : prefix256 (_root_.Array.replicate 25 0) msg = (lanes s3, pending) := by
    rw [← hInitial, show msg = (bvals p ++ bvals c) ++ bvals m by rfl, Parts.absorbPrefix_append (r := 136#usize) (by decide),
      he₁, ← hs2, hs3]
  have hu3' : u3.val = pending.length := hU3
  step as ⟨b4, hb4⟩
  step as ⟨last, hLast⟩
  step as ⟨marked, hMark, _⟩
  step as ⟨b5, hb5⟩
  step as ⟨block, hBlock⟩
  have hd : block.length = 136 := by rw [hBlock]; simp
  have hbytes : bvals block = pending ++ pad (136-pending.length) 31 := by
    rw [hBlock, bvals_to_slice, hb5,
      show abytes (b4.set 135#usize marked) = (abytes b4).set 135 marked.val by
        simp [abytes, Array.set_val_eq, List.map_set],
      hMark, UScalar.val_or]
    have hl : last.val = (abytes b4)[135]! := by
      rw [hLast, abytes, getElem!_pos _ _ (by simp), List.getElem_map]
    have hm : abytes b4 = (abytes b3).set u3.val 31 := by
      rw [hb4]; simp [abytes, Array.set_val_eq, List.map_set]
    rw [hl, hm, hb3, hu3']
    exact Parts.finalize_buffer (r := 136#usize) 31 pending (by change pending.length < 136; omega)
  step with block_spec s3 block (by omega) (pending ++ pad (136-pending.length) 31) 136 0 hd
    (by simp [hbytes]) as ⟨state, hState⟩
  have he := (hState.trans (Parts.absorbPrefix_finish (r := 136#usize) (by decide) 31 msg (lanes s3) pending he₂))
  step as ⟨dst, back, hDst, hBack⟩
  have hL : dst.length = 64 := by rw [Slice.length, hDst, Array.length_eq]; rfl
  step with squeeze_block_spec state dst (by omega) as ⟨result, hResult, hSqueeze⟩
  step
  step
  simp only [primitives.wipe_lanes, bind_ok, WP.spec_ok]
  rw [hBack, abytes_from_slice _ _ (hResult.trans hL : result.val.length = (64#usize).val),
    hSqueeze, hL, he, bytes64]
  rfl

end qum.keccak
