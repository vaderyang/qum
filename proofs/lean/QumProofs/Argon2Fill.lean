import QumProofs.Argon2Memory
import QumProofs.Argon2Index

open Aeneas Aeneas.Std Result qum.blake2b

namespace qum.kdf.algorithm

@[step] theorem address_block_spec (pass lane slice blocks passes counter : U32) :
    address_block pass lane slice blocks passes counter ⦃ out =>
      wordValues out = RFC9106.addressBlock pass.val lane.val slice.val blocks.val passes.val counter.val ⦄ := by
  unfold address_block
  simp only [lift, bind_ok]
  repeat (first | step with update_word | step with compress_spec)
  simp_all only [RFC9106.addressBlock, zero_block_values, UScalar.cast_bv_eq,
    UScalarTy.U64_numBits_eq]
  simp [RFC9106.zero, List.set, List.replicate]

@[step] theorem independent_word_spec (addresses : Block) (lane slice blocks passes first i : U32)
    (hc : i.val ≠ first.val → i.val % 128 ≠ 0 →
      wordValues addresses = RFC9106.addressBlock 0 lane.val slice.val blocks.val passes.val (1+i.val/128)) :
    independent_word addresses lane slice blocks passes first i ⦃ w next =>
      wordValues next = RFC9106.addressBlock 0 lane.val slice.val blocks.val passes.val (1+i.val/128) ∧
      w.bv = (wordValues next)[i.val % 128]! ⦄ := by
  unfold independent_word
  step as ⟨offset, ho⟩
  let generate := do
    let j ← i / 128#u32
    let c ← 1#u32 + j
    address_block 0#u32 lane slice blocks passes c
  have hg : generate ⦃ next => wordValues next =
      RFC9106.addressBlock 0 lane.val slice.val blocks.val passes.val (1+i.val/128) ⦄ := by
    unfold generate
    step*
  have ha : (if i = first then generate else if offset = 0#u32 then generate else ok addresses)
      ⦃ next => wordValues next =
        RFC9106.addressBlock 0 lane.val slice.val blocks.val passes.val (1+i.val/128) ⦄ := by
    split
    · exact hg
    · split
      · exact hg
      · simpa only [WP.spec_ok] using hc (by scalar_tac) (by scalar_tac)
  step with ha as ⟨next, hn⟩
  simp only [lift, bind_ok]
  step with index_word as ⟨w, hw⟩
  exact ⟨hn, by simpa [ho] using hw⟩

/-- The matrix contains the prescribed number of blocks, representable by the Rust indices. -/
structure MatrixFits (mem : Slice Block) (p s : U32) : Prop where
  lanes : 0 < p.val
  segment : 2 ≤ s.val
  size : mem.length = p.val*(4*s.val)
  fit : mem.length ≤ U32.max

private theorem MatrixFits.laneEnd {mem : Slice Block} {p s : U32} (h : MatrixFits mem p s)
    (lane : Nat) (hlane : lane < p.val) :
    lane*(4*s.val) + 4*s.val ≤ mem.length := by
  rw [h.size, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlane)

private theorem MatrixFits.laneLen {mem : Slice Block} {p s : U32} (h : MatrixFits mem p s) :
    4*s.val ≤ U32.max := by
  have h0 := h.laneEnd 0 h.lanes
  have hfit := h.fit
  omega

private theorem previous_column (column laneLen : U32) (hb : column.val < laneLen.val) :
    (if column = 0#u32 then laneLen - 1#u32 else column - 1#u32) ⦃ out =>
      out.val < laneLen.val ∧ out.val = RFC9106.predecessor column.val laneLen.val ⦄ := by
  split <;> rename_i hc
  · step as ⟨out, ho, _⟩
    exact ⟨by omega, by simp [RFC9106.predecessor, show column.val = 0 by scalar_tac, ho]⟩
  · step as ⟨out, ho, _⟩
    exact ⟨by omega, by simp [RFC9106.predecessor, show column.val ≠ 0 by scalar_tac, ho]⟩

private theorem reference_word (mem : Slice Block) (addresses : Block)
    (prev pass lane slice lanes laneLen passes first i : U32) (independent : Bool)
    (hi : prev.val < mem.length) (hfit : lanes.val*laneLen.val ≤ U32.max)
    (hind : independent = decide (pass.val = 0 ∧ slice.val < 2))
    (haddr : independent = true → i.val ≠ first.val → i.val % 128 ≠ 0 →
      wordValues addresses =
        RFC9106.addressBlock 0 lane.val slice.val (lanes.val*laneLen.val) passes.val (1+i.val/128)) :
    (if independent then do
      let size ← lanes * laneLen
      let (r, next) ← independent_word addresses lane slice size passes first i
      ok (next, r)
     else do
      let idx ← lift (UScalar.cast .Usize prev)
      let a ← Slice.index_usize mem idx
      let r ← Array.index_usize a 0#usize
      ok (addresses, r)) ⦃ next w =>
        (independent = true → wordValues next =
          RFC9106.addressBlock 0 lane.val slice.val (lanes.val*laneLen.val) passes.val (1+i.val/128)) ∧
        w.bv = (if pass.val = 0 ∧ slice.val < 2 then
          (RFC9106.addressBlock pass.val lane.val slice.val (lanes.val*laneLen.val)
              passes.val (1+i.val/128))[i.val % 128]!
          else ((memoryValues mem)[prev.val]!)[0]!) ⦄ := by
  cases independent
  · have hdep : ¬ (pass.val = 0 ∧ slice.val < 2) := by simpa only [decide_eq_false_iff_not] using hind.symm
    simp only [Bool.false_eq_true, reduceIte]
    simp only [lift, bind_ok]
    step with index_memory as ⟨block, hb⟩
    step with index_word as ⟨w, hw⟩
    simp only [false_implies, true_and, ite_eq_right hdep, hw, hb,
      U32.cast_Usize_val_eq]
  · have hcase : pass.val = 0 ∧ slice.val < 2 := by simpa only [decide_eq_true_eq] using hind.symm
    simp only [ite_true]
    step as ⟨size, hz⟩
    step with independent_word_spec addresses lane slice size passes first i
      (by intros; rw [hz]; apply haddr rfl <;> assumption) as ⟨w, next, hn, hw⟩
    rw [ite_eq_left hcase, hcase.1, hw, hn, hz]
    exact ⟨rfl, rfl⟩

private theorem xor_old (mem : Slice Block) (current pass : U32) (next : Block)
    (hi : current.val < mem.length) :
    (if pass != 0#u32 then do
      let old ← Slice.index_usize mem (UScalar.cast .Usize current)
      xor_block next old
     else ok next) ⦃ block => wordValues block =
        (if pass.val = 0 then wordValues next
         else RFC9106.xorBlock (wordValues next) (memoryValues mem)[current.val]!) ⦄ := by
  split <;> rename_i hp
  · have hp0 : pass.val ≠ 0 := by scalar_tac
    step with index_memory as ⟨old, ho⟩
    step with xor_block_spec as ⟨block, hb⟩
    simp [hp0, hb, ho]
  · have hp0 : pass.val = 0 := by scalar_tac
    simp [hp0]

private theorem segment_loop (mem : Slice Block) (pass slice lane lanes s passes laneLen laneStart : U32)
    (independent : Bool) (first reciprocal : U32) (addresses : Block) (i : U32)
    (hm : MatrixFits mem lanes s) (hlane : lane.val < lanes.val) (hslice : slice.val < 4)
    (hlen : laneLen.val = 4*s.val) (hstart : laneStart.val = lane.val*laneLen.val)
    (hind : independent = decide (pass.val = 0 ∧ slice.val < 2))
    (hfirst : first.val = RFC9106.firstBlock pass.val slice.val) (hi : first.val ≤ i.val)
    (hrec : reciprocal.val = U32.max / lanes.val)
    (hcache : independent = true → i.val ≠ first.val → i.val % 128 ≠ 0 →
      wordValues addresses =
        RFC9106.addressBlock 0 lane.val slice.val (lanes.val*laneLen.val) passes.val (1+i.val/128)) :
    fill_segment_loop mem pass slice lane lanes s passes laneLen laneStart independent first reciprocal addresses i ⦃ dst =>
      dst.length = mem.length ∧ memoryValues dst =
        (List.range' i.val (s.val-i.val)).foldl
          (fun a j => RFC9106.fillBlock a passes.val lanes.val s.val pass.val slice.val lane.val j)
          (memoryValues mem) ⦄ := by
  unfold fill_segment_loop
  split
  · have ilt : i.val < s.val := by scalar_tac
    have hseg := hm.segment
    have hfit := hm.fit
    have htotal : lanes.val*laneLen.val = mem.length := by rw [hlen, hm.size]
    have hrow := hm.laneEnd lane.val hlane
    have hrow' : laneStart.val+laneLen.val ≤ mem.length := by simpa only [hstart, hlen] using hrow
    have hmul := Nat.mul_le_mul_right s.val (show slice.val ≤ 3 by omega)
    step as ⟨base, hbase⟩
    step as ⟨column, hcol⟩
    have hcolfit : column.val < laneLen.val := by omega
    step with previous_column column laneLen hcolfit as ⟨prevCol, hprevfit, hprevCol⟩
    have hprevBound : laneStart.val + prevCol.val ≤ U32.max := by omega
    step as ⟨prev, hprev⟩
    have hprevMem : prev.val < mem.length := by omega
    step with reference_word mem addresses prev pass lane slice lanes laneLen passes first i independent
      hprevMem (htotal ▸ hfit) hind hcache as ⟨cached, rand, hcached, hrand⟩
    step with reference_lane_spec rand pass slice lane lanes reciprocal hlane hrec
      as ⟨refLane, hrefLaneFit, hrefLane⟩
    simp only [lift, bind_ok]
    have hsame : pass.val = 0 → slice.val = 0 →
        (decide (refLane = lane)) = true ∧ 2 ≤ i.val := by
      intro hp hs
      have hl : refLane.val = lane.val := by simpa [RFC9106.referenceLane, hp, hs] using hrefLane
      have hf : first.val = 2 := by simp [hfirst, RFC9106.firstBlock, hp, hs]
      exact ⟨by simpa [UScalar.eq_equiv] using hl, by omega⟩
    step with reference_column_spec (UScalar.cast .U32 rand) pass slice (decide (refLane = lane)) i s
      hm.segment hm.laneLen hslice ilt hsame as ⟨refCol, hrefColFit, hrefCol⟩
    have hrefRow := hm.laneEnd refLane.val hrefLaneFit
    have hrefRow' : refLane.val*laneLen.val + laneLen.val ≤ mem.length := by
      simpa only [hlen] using hrefRow
    step as ⟨refBase, hrefBase⟩
    have hrefBound : refBase.val + refCol.val ≤ U32.max := by omega
    step as ⟨reference, href⟩
    have hcurBound : laneStart.val + column.val ≤ U32.max := by omega
    step as ⟨current, hcurrent⟩
    have hcurMem : current.val < mem.length := by omega
    have hrefMem : reference.val < mem.length := by omega
    step with index_memory as ⟨prevBlock, hpBlock⟩
    step with index_memory as ⟨refBlock, hrBlock⟩
    step with compress_spec as ⟨g, hg⟩
    step with xor_old mem current pass g hcurMem as ⟨next, hn⟩
    step with update_memory as ⟨modified, hmLen, hmValues⟩
    simp only [primitives.wipe_lanes, bind_ok]
    step as ⟨j, hj⟩
    have hm' : MatrixFits modified lanes s :=
      ⟨hm.lanes, hm.segment, hmLen.trans hm.size, hmLen ▸ hfit⟩
    have hcache' : independent = true → j.val ≠ first.val → j.val % 128 ≠ 0 →
        wordValues cached =
          RFC9106.addressBlock 0 lane.val slice.val (lanes.val*laneLen.val) passes.val (1+j.val/128) := by
      intro hindep _ hoff
      have he : j.val/128 = i.val/128 := by omega
      rw [he]
      exact hcached hindep
    step with segment_loop modified pass slice lane lanes s passes laneLen laneStart independent first reciprocal cached j
      hm' hlane hslice hlen hstart hind hfirst (by omega) hrec hcache' as ⟨dst, hd, hdst⟩
    have hupdate : memoryValues modified =
        RFC9106.fillBlock (memoryValues mem) passes.val lanes.val s.val pass.val slice.val lane.val i.val := by
      have hprev' : prev.val =
          lane.val*(4*s.val)+RFC9106.predecessor (slice.val*s.val+i.val) (4*s.val) := by
        rw [hprev, hstart, hprevCol, hcol, hbase, hlen]
      have hcur' : current.val = lane.val*(4*s.val)+(slice.val*s.val+i.val) := by
        rw [hcurrent, hstart, hcol, hbase, hlen]
      have hLow : (UScalar.cast .U32 rand).val = rand.val % 2^32 := by
        rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
      have hSame : (decide (refLane = lane)) = (refLane.val == lane.val) := by
        simp [UScalar.eq_equiv, Lean.Grind.beq_eq_decide_eq]
      have hRandom := congrArg BitVec.toNat hrand
      change rand.val = _ at hRandom
      unfold RFC9106.fillBlock
      simp only [hmValues, hn, hg, hpBlock, hrBlock, U32.cast_Usize_val_eq,
        hcur', href, hrefBase, hrefCol, hSame, hrefLane, hLow, hRandom, hlen, hprev']
    exact ⟨hd.trans hmLen, by
      rw [hdst, hupdate, show s.val-i.val = (s.val-j.val)+1 by omega, List.range'_succ,
        List.foldl_cons, hj]⟩
  · simp [show s.val-i.val = 0 by scalar_tac]
termination_by s.val-i.val
decreasing_by scalar_decr_tac

@[step] theorem fill_segment_spec (mem : Slice Block) (pass slice lane lanes s passes : U32)
    (hm : MatrixFits mem lanes s) (hlane : lane.val < lanes.val) (hslice : slice.val < 4) :
    fill_segment mem pass slice lane lanes s passes ⦃ dst =>
      dst.length = mem.length ∧ memoryValues dst =
        RFC9106.fillSegment (memoryValues mem) passes.val lanes.val s.val pass.val slice.val lane.val ⦄ := by
  have hfit := hm.laneLen
  have hrow := hm.laneEnd lane.val hlane
  have hmem := hm.fit
  unfold fill_segment
  step as ⟨laneLen, hlen⟩
  have hstartFit : lane.val*laneLen.val ≤ U32.max := by rw [hlen]; omega
  step as ⟨laneStart, hstart⟩
  have hind : (if pass = 0#u32 then ok (decide (slice < 2#u32)) else ok false) ⦃ b =>
      b = decide (pass.val = 0 ∧ slice.val < 2) ⦄ := by
    split <;> rename_i hp
    · simp [show pass.val = 0 by scalar_tac, UScalar.lt_equiv]
    · simp [show pass.val ≠ 0 by scalar_tac]
  step with hind as ⟨ind, hind'⟩
  have hf : (if pass = 0#u32 then if slice = 0#u32 then ok 2#u32 else ok 0#u32 else ok 0#u32)
      ⦃ first => first.val = RFC9106.firstBlock pass.val slice.val ⦄ := by
    split <;> rename_i hp
    · split <;> simp_all [RFC9106.firstBlock, UScalar.eq_equiv]
    · simp_all [RFC9106.firstBlock, UScalar.eq_equiv]
  step with hf as ⟨first, hfirst⟩
  step as ⟨reciprocal, hrec⟩
  have hrec' : reciprocal.val = U32.max / lanes.val := by simpa [U32.rMax, U32.max_eq] using hrec
  step with segment_loop mem pass slice lane lanes s passes laneLen laneStart ind first reciprocal
    (Array.repeat 128#usize 0#u64) first hm hlane hslice hlen hstart hind' hfirst (by omega) hrec' (by simp)
    as ⟨dst, hd, hdst⟩
  exact ⟨hd, by simpa [RFC9106.fillSegment, hfirst] using hdst⟩

private theorem MatrixFits.sameLength {mem mem' : Slice Block} {p s : U32}
    (h : MatrixFits mem p s) (he : mem'.length = mem.length) : MatrixFits mem' p s :=
  ⟨h.lanes, h.segment, he.trans h.size, he ▸ h.fit⟩

private theorem lanes_loop (mem : Slice Block) (passes lanes s pass slice lane : U32)
    (hm : MatrixFits mem lanes s) (hslice : slice.val < 4) :
    fill_loop0_loop0_loop0 mem passes lanes s pass slice lane ⦃ dst =>
      dst.length = mem.length ∧ memoryValues dst =
        (List.range' lane.val (lanes.val-lane.val)).foldl
          (fun a l => RFC9106.fillSegment a passes.val lanes.val s.val pass.val slice.val l)
          (memoryValues mem) ⦄ := by
  unfold fill_loop0_loop0_loop0
  split
  · step with fill_segment_spec mem pass slice lane lanes s passes hm (by scalar_tac) hslice
      as ⟨next, hn, hnext⟩
    step as ⟨l, hl⟩
    step with lanes_loop next passes lanes s pass slice l (hm.sameLength hn) hslice as ⟨dst, hd, hv⟩
    exact ⟨hd.trans hn, by
      rw [hv, show lanes.val-lane.val = (lanes.val-l.val)+1 by scalar_tac, List.range'_succ,
        List.foldl_cons, hnext, hl]⟩
  · simp [show lanes.val-lane.val = 0 by scalar_tac]
termination_by lanes.val-lane.val
decreasing_by scalar_decr_tac

private theorem slices_loop (mem : Slice Block) (passes lanes s pass slice : U32)
    (hm : MatrixFits mem lanes s) :
    fill_loop0_loop0 mem passes lanes s pass slice ⦃ dst =>
      dst.length = mem.length ∧ memoryValues dst =
        (List.range' slice.val (4-slice.val)).foldl
          (fun a sl => RFC9106.fillSlice a passes.val lanes.val s.val pass.val sl)
          (memoryValues mem) ⦄ := by
  unfold fill_loop0_loop0
  split
  · step with lanes_loop mem passes lanes s pass slice 0#u32 hm (by scalar_tac) as ⟨next, hn, hnext⟩
    step as ⟨sl, hsl⟩
    step with slices_loop next passes lanes s pass sl (hm.sameLength hn) as ⟨dst, hd, hv⟩
    refine ⟨hd.trans hn, ?_⟩
    rw [hv, show 4-slice.val = (4-sl.val)+1 by scalar_tac, List.range'_succ, List.foldl_cons, hnext, hsl]
    simp [RFC9106.fillSlice, List.range_eq_range']
  · simp [show 4-slice.val = 0 by scalar_tac]
termination_by 4-slice.val
decreasing_by scalar_decr_tac

private theorem passes_loop (mem : Slice Block) (passes lanes s pass : U32) (hm : MatrixFits mem lanes s) :
    fill_loop0 mem passes lanes s pass ⦃ dst =>
      dst.length = mem.length ∧ memoryValues dst =
        (List.range' pass.val (passes.val-pass.val)).foldl
          (fun a r => RFC9106.fillPass a passes.val lanes.val s.val r) (memoryValues mem) ⦄ := by
  unfold fill_loop0
  split
  · step with slices_loop mem passes lanes s pass 0#u32 hm as ⟨next, hn, hnext⟩
    step as ⟨r, hr⟩
    step with passes_loop next passes lanes s r (hm.sameLength hn) as ⟨dst, hd, hv⟩
    refine ⟨hd.trans hn, ?_⟩
    rw [hv, show passes.val-pass.val = (passes.val-r.val)+1 by scalar_tac,
      List.range'_succ, List.foldl_cons, hnext, hr]
    simp [RFC9106.fillPass, List.range_eq_range']
  · simp [show passes.val-pass.val = 0 by scalar_tac]
termination_by passes.val-pass.val
decreasing_by scalar_decr_tac

@[step] theorem fill_spec (mem : Slice Block) (passes lanes s : U32) (hm : MatrixFits mem lanes s) :
    fill mem passes lanes s ⦃ dst => dst.length = mem.length ∧
      memoryValues dst = RFC9106.fill (memoryValues mem) passes.val lanes.val s.val ⦄ := by
  simpa [RFC9106.fill, List.range_eq_range'] using passes_loop mem passes lanes s 0#u32 hm

end qum.kdf.algorithm
