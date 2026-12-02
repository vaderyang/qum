import QumProofs.MldsaBall

open Aeneas Aeneas.Std Result

namespace qum.mldsa.sampling

open arith (Coefficients Canonical toPoly)

private def ballResult (c : Coefficients) (cursor : U32) : Option Fips204.Poly :=
  if cursor.val ≤ 221 then some (toPoly c) else none

private theorem insert_eq (a b : Coefficients) (i : Usize) (j sign : U32)
    (hj : j.val < 256) (h : b.val = (a.val.set i.val a.val[j.val]!).set j.val sign) :
    toPoly b = ((toPoly a).set! i.val (toPoly a)[j.val]!).set! j.val sign.val := by
  have hb : j.val < a.val.length := by simpa
  apply _root_.Array.toList_inj.1
  simp only [_root_.Array.toList_set!, toPoly, List.toList_toArray, h, List.map_set]
  rw [getElem!_pos a.val j.val hb, getElem!_pos _ j.val (by simpa using hj)]
  simp only [List.getElem_toArray, List.getElem_map]

private theorem sample_loop (tau : Usize) (bytes : Array U8 221#usize) (c : Coefficients)
    (cursor : U32) (t : Usize) (htau : tau.val ≤ 64) (hc : 8 ≤ cursor.val) (hCan : Canonical c) :
    sample_in_ball_loop tau c bytes cursor t ⦃ out last =>
      Canonical out ∧ ballResult out last =
        if cursor.val ≤ 221 then Fips204.sampleBallLoop tau.val (abytes bytes)
          (tau.val - t.val) t.val ((abytes bytes).drop cursor.val) (toPoly c)
        else none ⦄ := by
  unfold sample_in_ball_loop
  split
  · rename_i hlt
    have hlt' : t.val < tau.val := hlt
    simp only [arith.N]
    step as ⟨base, hbase, _⟩
    step as ⟨pivot, hpivot⟩
    have hp : pivot.val < 256 := by omega
    step as ⟨pivotWord, hpw⟩
    have hpw' : pivotWord.val = pivot.val := by
      simp [hpw, UScalar.cast_val_eq, UScalarTy.numBits]
      omega
    step with ball_index_spec bytes cursor pivotWord as ⟨j, next, hj, hn, hspec⟩
    have hnext : 8 ≤ next.val := by omega
    have hjp : j.val ≤ pivot.val := by omega
    have hj' : j.val < 256 := by omega
    have hspec' :
        (if next.val ≤ 221 then some (j.val, (abytes bytes).drop next.val) else none) =
          Fips204.nextBallIndex pivot.val ((abytes bytes).drop cursor.val) := by
      simpa only [hpw', max_eq_left hc] using hspec
    step as ⟨index, hindex⟩
    step as ⟨byte, hbyte⟩
    step as ⟨shift, hshift⟩
    step as ⟨shifted, hshifted, _⟩
    step as ⟨oneBit, hOneBit, _⟩
    step as ⟨bit, hbit⟩
    have ha : (abytes bytes)[t.val/8]! = byte.val := by
      have hb : t.val / 8 < (abytes bytes).length := by simp [abytes]; omega
      rw [getElem!_pos (abytes bytes) _ hb]
      simp only [abytes, List.getElem_map]
      simp only [hindex, hbyte]
    have hb : bit.val = ((abytes bytes)[t.val/8]! >>> (t.val%8)) % 2 := by
      simp [hbit, hOneBit, UScalar.val_and, ha, hshifted, hshift]
    have hb' : bit.val < 2 := by rw [hb]; omega
    simp only [arith.Q]
    step as ⟨scale, hscale, _⟩
    step as ⟨neg, hneg⟩
    step as ⟨sign, hsign⟩
    have hsign' : sign.val = Fips204.ballSign (abytes bytes) t.val := by
      unfold Fips204.ballSign
      rw [← hb, hsign, hneg, hscale]
      simp only [Fips204.q]
      split <;> omega
    step with ball_insert_spec c pivot j sign hp hjp as ⟨c1, hc1⟩
    have hs : sign.val < Fips204.q := by
      rw [hsign',Fips204.ballSign]
      split <;> decide
    have hjCan : c.val[j.val]!.val < Fips204.q := by
      have hJ : j.val < c.val.length := by simpa using hj'
      rw [getElem!_pos c.val j.val hJ]
      exact arith.canonical_get hCan _ hJ
    have hcCan : Canonical c1 := by
      intro x hx
      rw [hc1] at hx
      rcases List.mem_or_eq_of_mem_set hx with hm | hm
      · rcases List.mem_or_eq_of_mem_set hm with h0 | h0
        · exact hCan _ h0
        · exact h0 ▸ hjCan
      · exact hm ▸ hs
    step as ⟨t1, ht1⟩
    step with sample_loop tau bytes c1 next t1 htau hnext hcCan as ⟨out, last, hCan', ho⟩
    refine ⟨hCan',?_⟩
    have hp' : pivot.val = Fips204.n - tau.val + t.val := by
      simp only [Fips204.n, hpivot, hbase]
    have hc1' := insert_eq c c1 pivot j sign hj' hc1
    have hfuel : tau.val-t.val = (tau.val-(t.val+1))+1 := by omega
    rw [ho, ht1, hfuel, Fips204.sampleBallLoop, ← hp', ← hspec']
    by_cases hm : next.val ≤ 221
    · have hbcur : cursor.val ≤ 221 := by omega
      simp [hm, hbcur, hc1', hsign']
    · simp [hm]
  · rename_i hge
    have hzero : tau.val-t.val = 0 := by scalar_tac
    simp [hzero, ballResult, Fips204.sampleBallLoop,hCan]
termination_by Usize.max - t.val
decreasing_by scalar_decr_tac

/-- The extracted sampler, including its SHAKE256 input stream and exhaustion
    result, implements FIPS 204 Algorithm 29 with the Appendix C budget. -/
theorem sample_in_ball_canonical (p : Fips204.Params) (tau : Usize) (seed : Slice U8)
    (htau : tau.val = p.tau) (h : tau.val ≤ 64) :
    sample_in_ball tau seed (Array.repeat 256#usize 0#u32) ⦃ success c =>
      Canonical c ∧ (success = 0#u8 ∨ success = 1#u8) ∧
      (if success = 1#u8 then some (toPoly c) else none) = Fips204.sampleInBall p (bvals seed) ⦄ := by
  unfold sample_in_ball
  step as ⟨scratch, back, hScratch, hBack⟩
  step with keccak.shake256_spec seed scratch as ⟨sample, hlen, hxof⟩
  let bytes := back sample
  have he : abytes bytes = Fips202.shake256 (bvals seed) Fips204.sampleInBallBytes := by
    have hs : scratch.length = (221#usize).val := by rw [Slice.length, hScratch, Array.length_eq]
    have hsize : sample.val.length = (221#usize).val := hlen.trans hs
    change abytes (back sample) = _
    rw [hBack, abytes_from_slice _ _ hsize, hxof, hs]
    rfl
  have hCan : Canonical (Array.repeat 256#usize 0#u32) := by
    intro x hx
    rw [Array.repeat_val] at hx
    have he := List.eq_of_mem_replicate hx
    rw [he]
    decide
  step with sample_loop tau bytes (Array.repeat 256#usize 0#u32) 8#u32 0#usize h (by decide) hCan
    as ⟨out, last, hOutCan, ho⟩
  step
  simp only [primitives.wipe_bytes, bind_ok, BALL_BYTES, lift, WP.spec_ok]
  have hzero : toPoly (Array.repeat 256#usize 0#u32) = Fips204.zeroPoly := by
    apply _root_.Array.toList_inj.1
    simp only [toPoly, Fips204.zeroPoly, Fips204.n, Array.repeat_val,
      List.toList_toArray, List.map_replicate, _root_.Array.toList_replicate]
    rfl
  have hb : abytes (back sample) = Fips202.shake256 (bvals seed) Fips204.sampleInBallBytes := he
  have hOut : ballResult out last = Fips204.sampleInBall p (bvals seed) := by
    simpa [Fips204.sampleInBall, htau, hzero, hb] using ho
  simp only [ballResult] at hOut
  have hlim : (UScalar.cast .U32 (221#usize)).val = 221 := by
    simp [UScalar.cast_val_eq, UScalarTy.numBits]
  simp only [at_least_eq, hlim, bind_ok, lift, WP.spec_ok, WP.uncurry'_pair]
  by_cases hs : last.val ≤ 221
  · have hcast : UScalar.cast .U8 1#u32 = 1#u8 := by decide
    simpa only [hs, if_pos, hcast, ↓reduceIte] using
      And.intro hOutCan (And.intro (by decide : 1#u8 = 0#u8 ∨ 1#u8 = 1#u8) hOut)
  · have hcast : UScalar.cast .U8 0#u32 = 0#u8 := by decide
    simpa only [hs, if_neg, hcast, ↓reduceIte, show (0#u8 = 1#u8) = False by decide] using
      And.intro hOutCan (And.intro (by decide : 0#u8 = 0#u8 ∨ 0#u8 = 1#u8) hOut)

theorem sample_in_ball_spec (p : Fips204.Params) (tau : Usize) (seed : Slice U8)
    (htau : tau.val = p.tau) (h : tau.val ≤ 64) :
    sample_in_ball tau seed (Array.repeat 256#usize 0#u32) ⦃ success c =>
      (success = 0#u8 ∨ success = 1#u8) ∧
      (if success = 1#u8 then some (toPoly c) else none) = Fips204.sampleInBall p (bvals seed) ⦄ := by
  step with sample_in_ball_canonical p tau seed htau h as ⟨success,c,_,hBits,hOut⟩
  exact ⟨hBits,hOut⟩

end qum.mldsa.sampling
