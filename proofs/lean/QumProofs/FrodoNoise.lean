import QumProofs.FrodoCodec
import QumProofs.FrodoSampling
import QumProofs.FrodoShake

open Aeneas Aeneas.Std Result

namespace qum.frodokem

private theorem rate_value : RATE.val = 136 := by simp [RATE]

/-- Initialize the sampler by absorbing the exact domain byte and seed. -/
theorem noise_start_spec (domain : U8) (seed : Slice U8) (hs : seed.length = 64) :
    noise_start domain seed ⦃ out =>
      keccak.lanes out.state = Fips202.absorb 136 31 (domain.val :: bvals seed) ∧
      out.used.val = 136 ⦄ := by
  unfold noise_start
  let initial := Array.repeat 65#usize 0#u8
  step as ⟨input, hInput⟩
  step as ⟨dst, back, hDst, hBack⟩
  have hDstLen : dst.length = 65 := by rw [Slice.length, hDst, Array.length_eq]; rfl
  step with copy_bytes_spec dst 1#usize seed (by scalar_tac) as ⟨copied, hCopied⟩
  have hc := copy_into input dst copied seed 1 hDst hCopied
  step as ⟨src, hSrc⟩
  have hBytes : bvals src = domain.val :: bvals seed := by
    rw [hSrc, bvals_to_slice, hBack, abytes_from_slice _ _ hc.2, hc.1, hInput]
    have hd : abytes (initial.set 0#usize domain) = (abytes initial).setSlice! 0 [domain.val] := by
      have hNonempty : 1 ≤ (abytes initial).length := by rw [abytes_length]; decide
      rw [setSlice_cons _ _ _ _ hNonempty, setSlice_nil]
      simp [abytes, Array.set_val_eq, List.map_set]
    rw [hd]
    exact fill2 (abytes initial) [domain.val] (bvals seed)
      (by rw [abytes_length, bvals_length, hs]; rfl)
  step with keccak.shake256_absorb_spec src as ⟨state, hState⟩
  step
  step
  exact ⟨by rw [hState, hBytes], rate_value⟩

private def samplePair (bytes : List Nat) (offset : Nat) : Nat :=
  FrodoSpec.sample (FrodoSpec.wordLE bytes[offset]! bytes[offset+1]!)

private theorem consume_pair (state : keccak.State) (block : Array U8 136#usize) (i : Usize)
    (hi : i.val + 1 < 136) :
    (do
      let low ← Array.index_usize block i
      let j ← i + 1#usize
      let high ← Array.index_usize block j
      let word ← join_le low high
      let sample ← sample_word word
      let next ← i + 2#usize
      ok (sample, Noise.mk state block next)) ⦃ sample out =>
        out.state = state ∧ out.block = block ∧ out.used.val = i.val + 2 ∧
          sample.val = samplePair (abytes block) i.val ⦄ := by
  step as ⟨low, hLow⟩
  step as ⟨j, hJ⟩
  step as ⟨high, hHigh⟩
  step with join_le_spec low high as ⟨word, hWord⟩
  step with sample_word_spec word as ⟨sample, hSample⟩
  step as ⟨next, hNext⟩
  refine ⟨hNext, ?_⟩
  unfold samplePair
  rw [hSample, hWord, abytes, ← hJ, getElem!_pos (block.val.map (·.val)) i.val (by simp; omega),
    getElem!_pos (block.val.map (·.val)) j.val (by simp; omega),
    List.getElem_map, List.getElem_map, hLow, hHigh]

/-- A draw always consumes one little-endian pair. On a rate boundary
    the new block and following state come from the FIPS 202 squeeze. -/
theorem noise_word_spec (noise : Noise)
    (h : noise.used.val = 136 ∨ noise.used.val + 1 < 136) :
    noise_word noise ⦃ sample out =>
      if noise.used = RATE then
        keccak.lanes out.state = Fips202.keccakF1600 (keccak.lanes noise.state) ∧
        abytes out.block = Fips202.rateBytes (keccak.lanes noise.state) 136 ∧
        out.used.val = 2 ∧ sample.val = samplePair (abytes out.block) 0
      else
        out.state = noise.state ∧ out.block = noise.block ∧ out.used.val = noise.used.val + 2 ∧
        sample.val = samplePair (abytes out.block) noise.used.val ⦄ := by
  have prepare :
      (if noise.used = RATE then do
        let (state, block) ← keccak.shake256_read_block noise.state noise.block
        ok (state, block, 0#usize)
      else ok (noise.state, noise.block, noise.used)) ⦃ state block i =>
        i.val + 1 < 136 ∧
          (if noise.used = RATE then
            keccak.lanes state = Fips202.keccakF1600 (keccak.lanes noise.state) ∧
            abytes block = Fips202.rateBytes (keccak.lanes noise.state) 136 ∧ i.val = 0
          else state = noise.state ∧ block = noise.block ∧ i = noise.used) ⦄ := by
    by_cases eq : noise.used = RATE
    · simp only [eq, ite_true]
      step with keccak.shake256_read_block_spec noise.state noise.block as ⟨state, block, hs, hb⟩
      exact ⟨by decide, hs, hb, rfl⟩
    · have hUsed : noise.used.val + 1 < 136 := by
        rcases h with hf | hb
        · exact False.elim (eq (UScalar.eq_of_val_eq (hf.trans rate_value.symm)))
        · exact hb
      simpa [eq] using hUsed
  unfold noise_word
  step with prepare as ⟨state, block, cursor, hBound, hPrepare⟩
  refine WP.spec_mono (consume_pair state block cursor hBound) ?_
  rintro ⟨sample, out⟩ ⟨hs, hb, hUsed, hSample⟩
  by_cases eq : noise.used = RATE
  · simp only [eq, ite_true] at hPrepare ⊢
    obtain ⟨hState, hBlock, hCursor⟩ := hPrepare
    exact ⟨hs ▸ hState, hb ▸ hBlock, by omega, by rwa [hb, ← hCursor]⟩
  · simp only [eq, ↓reduceIte] at hPrepare ⊢
    obtain ⟨hState, hBlock, hCursor⟩ := hPrepare
    exact ⟨hs.trans hState, hb.trans hBlock, hCursor ▸ hUsed, by rwa [hb, ← hCursor]⟩

/-- At a rate boundary the cursor is exhausted. Otherwise it indexes the
    cached block, while the Keccak state is ready to emit the following block. -/
def NoiseAt (initial : Fips202.State) (words : Nat) (noise : Noise) : Prop :=
  noise.used.val = (if words % 68 = 0 then 136 else 2*(words%68)) ∧
  keccak.lanes noise.state = keccak.shake256Block initial ((words+67)/68) ∧
  (words % 68 ≠ 0 →
    abytes noise.block = Fips202.rateBytes (keccak.shake256Block initial (words/68)) 136)

theorem noise_start_stream_spec (domain : U8) (seed : Slice U8) (hs : seed.length = 64) :
    noise_start domain seed ⦃ out =>
      NoiseAt (Fips202.absorb 136 31 (domain.val :: bvals seed)) 0 out ⦄ := by
  apply WP.spec_mono (noise_start_spec domain seed hs)
  rintro out ⟨state, used⟩
  simpa [NoiseAt, keccak.shake256Block] using ⟨used, state⟩

private def streamSample (initial : Fips202.State) (i : Nat) : Nat :=
  samplePair (Fips202.rateBytes (keccak.shake256Block initial (i/68)) 136) (2*(i%68))

private theorem stream_sample_eq (msg : List Nat) (len i : Nat) (hi : 2*i+1 < len) :
    streamSample (Fips202.absorb 136 31 msg) i =
      FrodoSpec.sample (FrodoSpec.wordAt true (Fips202.shake256 msg len).toArray i) := by
  simp only [streamSample, samplePair, FrodoSpec.wordAt, ite_true, List.getElem!_toArray]
  rw [keccak.shake256_byte msg len (2*i) (by omega), keccak.shake256_byte msg len (2*i+1) hi,
    show (2*i)/136 = i/68 by omega, show (2*i+1)/136 = i/68 by omega,
    show (2*i)%136 = 2*(i%68) by omega, show (2*i+1)%136 = 2*(i%68)+1 by omega]

private theorem noise_word_stream (initial : Fips202.State) (i : Nat) (noise : Noise)
    (h : NoiseAt initial i noise) : noise_word noise ⦃ sample out =>
      NoiseAt initial (i+1) out ∧ sample.val = streamSample initial i ⦄ := by
  obtain ⟨used, state, block⟩ := h
  have hUsed : noise.used.val = 136 ∨ noise.used.val + 1 < 136 := by
    rw [used]; split <;> omega
  apply WP.spec_mono (noise_word_spec noise hUsed)
  rintro ⟨sample, out⟩ hw
  change (if noise.used = RATE then _ else _) at hw
  by_cases boundary : i % 68 = 0
  · have eq : noise.used = RATE := by
      apply UScalar.eq_of_val_eq
      simpa only [boundary, ite_true, rate_value] using used
    simp only [eq, ite_true] at hw
    obtain ⟨nextState, nextBlock, nextUsed, draw⟩ := hw
    have hNow : (i+67)/68 = i/68 := by omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [nextUsed, show (i+1)%68 = 1 by omega]; rfl
    · rw [nextState, state, hNow, show (i+1+67)/68 = i/68+1 by omega, keccak.shake256Block]
    · intro _
      rw [nextBlock, state, hNow, show (i+1)/68 = i/68 by omega]
    · rw [draw, nextBlock, state, hNow, streamSample, boundary, Nat.mul_zero]
  · have ne : noise.used ≠ RATE := by
      intro eq
      rw [eq, rate_value, ite_eq_right boundary] at used
      omega
    simp only [ne, ite_false] at hw
    obtain ⟨nextState, nextBlock, nextUsed, draw⟩ := hw
    rw [ite_eq_right boundary] at used
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [nextUsed, used]; split <;> omega
    · rw [nextState, state, show (i+1+67)/68 = (i+67)/68 by omega]
    · intro nextPartial
      rw [nextBlock, block boundary, show (i+1)/68 = i/68 by omega]
    · rw [draw, nextBlock, block boundary, used, streamSample]

private theorem sample_row {r c : Usize} (initial : Fips202.State) (start : Nat)
    (noise : Noise) (m : Array (Array U16 c) r) (i j : Usize)
    (hi : i.val < r.val) (hj : j.val ≤ c.val)
    (hAt : NoiseAt initial (start+j.val) noise) :
    sample_matrix_loop0_loop0 noise m i j ⦃ out result =>
      NoiseAt initial (start+c.val) out ∧
      ∀ a < r.val, ∀ b < c.val, coefficient result a b =
        if a = i.val ∧ j.val ≤ b then streamSample initial (start+b)
        else coefficient m a b ⦄ := by
  unfold sample_matrix_loop0_loop0
  split
  · rename_i hlt
    step with noise_word_stream initial (start+j.val) noise hAt as ⟨word, nextNoise, cursor, draw⟩
    step as ⟨row, back, hRow, hBack⟩
    step as ⟨written, hWritten⟩
    step as ⟨next, hNext⟩
    step with sample_row initial start nextNoise (back written) i next hi (by scalar_tac)
      (by rw [hNext, ← Nat.add_assoc]; exact cursor) as ⟨out, result, hOut, hResult⟩
    refine ⟨hOut, ?_⟩
    intro a ha b hb
    rw [hResult a ha b hb, hNext, hBack, hWritten, hRow,
      ← getElem!_pos _ i.val (by simpa using hi), coefficient_set _ _ _ _ _ ha hb]
    by_cases he : a = i.val ∧ b = j.val
    · obtain ⟨rfl, rfl⟩ := he
      simp [draw]
    · have hp : (a = i.val ∧ j.val+1 ≤ b) ↔ (a = i.val ∧ j.val ≤ b) := by omega
      simp only [he, ite_false, hp]
  · have he : j.val = c.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry'_pair, he] at hAt ⊢
    exact ⟨hAt, fun a ha b hb => (ite_eq_right (by omega)).symm⟩
termination_by c.val - j.val
decreasing_by scalar_decr_tac

private theorem sample_rows {r c : Usize} (initial : Fips202.State) (start : Nat)
    (noise : Noise) (m : Array (Array U16 c) r) (i : Usize) (hi : i.val ≤ r.val)
    (hAt : NoiseAt initial (start+i.val*c.val) noise) :
    sample_matrix_loop0 noise m i ⦃ out result =>
      NoiseAt initial (start+r.val*c.val) out ∧
      ∀ a < r.val, ∀ b < c.val, coefficient result a b =
        if i.val ≤ a then streamSample initial (start+a*c.val+b)
        else coefficient m a b ⦄ := by
  unfold sample_matrix_loop0
  split
  · rename_i hlt
    step with sample_row initial (start+i.val*c.val) noise m i 0#usize hlt (by simp)
      (by simpa using hAt) as ⟨nextNoise, written, cursor, hWritten⟩
    step as ⟨next, hNext⟩
    step with sample_rows initial start nextNoise written next (by scalar_tac)
      (by rw [hNext, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact cursor)
      as ⟨out, result, hOut, hResult⟩
    refine ⟨hOut, ?_⟩
    intro a ha b hb
    rw [hResult a ha b hb, hNext, hWritten a ha b hb]
    by_cases he : a = i.val
    · subst a; simp
    · simp only [he, false_and, ite_false, show i.val+1 ≤ a ↔ i.val ≤ a by omega]
  · have he : i.val = r.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry'_pair, he] at hAt ⊢
    exact ⟨hAt, fun a ha b hb => (ite_eq_right (by omega)).symm⟩
termination_by r.val - i.val
decreasing_by scalar_decr_tac

/-- A complete row-major fill consumes exactly its specified consecutive
    word range. Its final cursor can be passed to the next matrix fill. -/
theorem sample_matrix_spec {r c : Usize} (msg : List Nat) (len start : Nat)
    (noise : Noise) (m : Array (Array U16 c) r)
    (hAt : NoiseAt (Fips202.absorb 136 31 msg) start noise)
    (hlen : 2*(start+r.val*c.val) ≤ len) :
    sample_matrix noise m ⦃ out result =>
      NoiseAt (Fips202.absorb 136 31 msg) (start+r.val*c.val) out ∧
      matrixOf result = FrodoSpec.sampleMatrix (Fips202.shake256 msg len).toArray
        start r.val c.val ⦄ := by
  unfold sample_matrix
  step with sample_rows (Fips202.absorb 136 31 msg) start noise m 0#usize (by simp)
    (by simpa using hAt) as ⟨out, result, hOut, hResult⟩
  refine ⟨hOut, matrix_congr ?_⟩
  intro a ha b hb
  have hbnd : (a+1)*c.val ≤ r.val*c.val := Nat.mul_le_mul_right _ (by omega)
  rw [hResult a ha b hb, ite_eq_left (Nat.zero_le a)]
  exact stream_sample_eq msg len (start+a*c.val+b) (by rw [Nat.add_mul, Nat.one_mul] at hbnd; omega)

end qum.frodokem
