import QumProofs.MldsaBounds
import QumProofs.Kpke

open Aeneas Aeneas.Std Result

namespace qum.mldsa.codec

open qum.mldsa.sampling (takeMapped)

private abbrev HintRow := Array U8 256#usize
private abbrev HintVector := Array HintRow 8#usize

def hintPoly (a : HintRow) : Fips204.Poly := (abytes a).toArray

private theorem hint_set (r : HintRow) (i : Usize) :
    hintPoly (r.set i 1#u8) = (hintPoly r).set! i.val 1 := by
  apply _root_.Array.toList_inj.mp
  simp [hintPoly, abytes, Array.set_val_eq,List.map_set,_root_.Array.toList_set!]

private def rowStep (bytes : Fips204.Bytes) (start : Nat) (j : Nat) (bits : Fips204.Poly) :
    Option (ForInStep Fips204.Poly) :=
  if j > start && bytes[j-1]! >= bytes[j]! then none
  else some (.yield (bits.set! bytes[j]! 1))

private def decodeRow (bytes : Fips204.Bytes) (start j len : Nat) (bits : Fips204.Poly) :
    Option Fips204.Poly :=
  forIn (List.range' j len) bits (rowStep bytes start)

private theorem row_base (bytes : Fips204.Bytes) (start j : Nat) (bits : Fips204.Poly) :
    decodeRow bytes start j 0 bits = some bits := rfl

private theorem row_succ (bytes : Fips204.Bytes) (start j len : Nat) (bits : Fips204.Poly) :
    decodeRow bytes start j (len+1) bits =
      if j > start && bytes[j-1]! >= bytes[j]! then none
      else decodeRow bytes start (j+1) len (bits.set! bytes[j]! 1) := by
  unfold decodeRow
  rw [List.range'_succ, List.forIn_cons, rowStep]
  split <;> rfl

private theorem byte_eq (s : Slice U8) (i : Usize) (x : U8)
    (h : i.val < s.val.length) (hx : x = s.val[i.val]) :
    x.val = (bvals s)[i.val]! := by rw [bvals_get s i.val h, hx]

private theorem hint_row_loop (input : Slice U8) (start stop : Usize) (row : HintRow) (j : Usize)
    (hStart : start.val ≤ j.val) (hEnd : stop.val ≤ input.length) :
    unpack_hint_row_loop input start stop row j ⦃ accepted out =>
      (if accepted then some (hintPoly out) else none) =
        decodeRow (bvals input) start.val j.val (stop.val-j.val) (hintPoly row) ⦄ := by
  unfold unpack_hint_row_loop
  split
  · rename_i hloop
    have hj : j.val < stop.val := hloop
    have hFuel : stop.val-j.val = (stop.val-(j.val+1))+1 := by omega
    rw [hFuel,row_succ]
    split
    · rename_i habove
      have hAbove : start.val < j.val := habove
      step as ⟨prev,hPrev⟩
      step as ⟨prevByte,hPrevByte⟩
      step as ⟨b,hb⟩
      have h1 : prevByte.val = (bvals input)[j.val-1]! := by
        rw [← hPrev]
        exact byte_eq input prev prevByte (by scalar_tac) hPrevByte
      have h2 : b.val = (bvals input)[j.val]! := byte_eq input j b (by scalar_tac) hb
      split
      · rename_i hge
        have hBad : (bvals input)[j.val-1]! ≥ (bvals input)[j.val]! := by rw [← h1,← h2]; exact hge
        simp only [WP.spec_ok,hAbove,hBad,decide_true,Bool.true_and,↓reduceIte]
        rfl
      · rename_i hlt
        have hGood : ¬ (bvals input)[j.val-1]! ≥ (bvals input)[j.val]! := by
          rw [← h1,← h2]; exact hlt
        step as ⟨i,hi⟩
        have hi' : i.val = b.val := by rw [hi,U8.cast_Usize_val_eq]
        step as ⟨buf,hBuf⟩
        step as ⟨next,hNext⟩
        step with hint_row_loop input start stop buf next (by omega) hEnd as ⟨ok1,out,hOut⟩
        rw [hOut,hNext,hBuf,hint_set,hi',h2]
        simp only [hAbove,hGood,decide_true,decide_false,Bool.true_and,Bool.false_eq_true,↓reduceIte]
    · rename_i hnew
      have hHere : ¬j.val > start.val := hnew
      step as ⟨b,hb⟩
      have h2 : b.val = (bvals input)[j.val]! := byte_eq input j b (by scalar_tac) hb
      step as ⟨i,hi⟩
      have hi' : i.val = b.val := by rw [hi,U8.cast_Usize_val_eq]
      step as ⟨buf,hBuf⟩
      step as ⟨next,hNext⟩
      step with hint_row_loop input start stop buf next (by omega) hEnd as ⟨ok1,out,hOut⟩
      rw [hOut,hNext,hBuf,hint_set,hi',h2]
      simp [hHere]
  · rename_i hstop
    have he : stop.val - j.val = 0 := by scalar_tac
    simp [he,row_base]
termination_by Usize.max - j.val
decreasing_by all_goals scalar_decr_tac

/-- Within one row, decoding checks strict order and sets exactly the listed indices. -/
theorem unpack_hint_row_spec (input : Slice U8) (start stop : Usize) (row : HintRow)
    (hEnd : stop.val ≤ input.length) :
    unpack_hint_row input start stop row ⦃ accepted out =>
      (if accepted then some (hintPoly out) else none) =
        decodeRow (bvals input) start.val start.val (stop.val-start.val) (hintPoly row) ⦄ :=
  hint_row_loop input start stop row start (by simp) hEnd

def hintsAt (h : HintVector) (len : Nat) : Fips204.Vector :=
  (takeMapped hintPoly h len).toArray

private theorem append_hint (h : HintVector) (i : Usize) (x : HintRow) (hi : i.val < 8) :
    hintsAt (h.set i x) (i.val+1) = (hintsAt h i.val).push (hintPoly x) := by
  apply _root_.Array.toList_inj.mp
  simp only [hintsAt,takeMapped,List.toList_toArray,_root_.Array.toList_push,Array.set_val_eq]
  rw [List.take_succ_eq_append_getElem (by simpa using hi),List.getElem_set_self,
    List.take_set_of_le (le_refl _),List.map_append]
  rfl

private def rowLimit (bytes : Fips204.Bytes) (omega row : Nat) : Nat := bytes[omega+row]!

private def decodeStep (bytes : Fips204.Bytes) (omega index : Nat) (st : Fips204.Vector × Nat) :
    Option (ForInStep (Fips204.Vector × Nat)) := do
  let stop := rowLimit bytes omega index
  if stop < st.2 || stop > omega then none
  else do
    let bits ← decodeRow bytes st.2 st.2 (stop-st.2) Fips204.zeroPoly
    return .yield (st.1.push bits, stop)

private def decodeRows (bytes : Fips204.Bytes) (omega start row count : Nat) (h : Fips204.Vector) :
    Option (Fips204.Vector × Nat) :=
  forIn (List.range' row count) (h,start) (decodeStep bytes omega)

private theorem rows_succ (bytes : Fips204.Bytes) (omega start row count : Nat) (h : Fips204.Vector) :
    decodeRows bytes omega start row (count+1) h = (do
      let stop := rowLimit bytes omega row
      if stop < start || stop > omega then none
      else do
        let bits ← decodeRow bytes start start (stop-start) Fips204.zeroPoly
        decodeRows bytes omega stop (row+1) count (h.push bits) : Option _) := by
  unfold decodeRows
  rw [List.range'_succ,List.forIn_cons,decodeStep]
  dsimp only
  split
  · rfl
  · cases decodeRow bytes start start (rowLimit bytes omega row-start) Fips204.zeroPoly <;> rfl

private theorem padding_loop (omega : Usize) (input : Slice U8) (i : Usize) (valid : Bool)
    (hLen : omega.val ≤ input.length) :
    hint_bit_unpack_loop1 omega input i valid ⦃ success =>
      success = (valid && (Fips204.block (bvals input) i.val (omega.val-i.val)).all (· == 0)) ⦄ := by
  unfold hint_bit_unpack_loop1
  split
  · rename_i hIt
    have hi : i.val < omega.val := hIt
    cases valid
    · simp
    · simp only [↓reduceIte]
      step as ⟨x,hX⟩
      have hb : x.val = (bvals input)[i.val]! := byte_eq input i x (by scalar_tac) hX
      step as ⟨next,hNext⟩
      step with padding_loop omega input next (decide (x = 0#u8)) hLen as ⟨ok1,hOut⟩
      have hv : decide (x = 0#u8) = ((bvals input)[i.val]! == 0) := by
        have he : x = 0#u8 ↔ x.val = 0 := by scalar_tac
        rw [← hb]
        by_cases h : x.val = 0
        · simp [h, he.mpr h]
        · simp [h, fun hs => h (he.mp hs)]
      rw [hOut,hNext,hv]
      unfold Fips204.block
      have hI : i.val < (bvals input).length := by rw [bvals_length]; omega
      conv_rhs => rw [List.drop_eq_getElem_cons hI, show omega.val-i.val = (omega.val-(i.val+1))+1 by omega,
        List.take_succ_cons, List.all_cons]
      rw [getElem!_pos (bvals input) i.val hI]
      simp
  · rename_i hstop
    have he : omega.val-i.val = 0 := by scalar_tac
    simp [Fips204.block,he]
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

private theorem hint_row_update (p : Params) (input : Slice U8) (h : HintVector) (start stop row : Usize)
    (hh : hintPoly h.val[row.val]! = Fips204.zeroPoly) (hr : row.val < 8)
    (hl : p.omega.val ≤ input.length) :
    (if stop < start then ok (h,false)
     else if stop > p.omega then ok (h,false)
     else do
       let (cur,put) ← Array.index_mut_usize h row
       let (valid,next) ← unpack_hint_row input start stop cur
       ok (put next,valid)) ⦃ out valid =>
      (∀ i < 8, i ≠ row.val → out.val[i]! = h.val[i]!) ∧
      (if valid then some (hintsAt out (row.val+1)) else none) =
        (if stop.val < start.val || stop.val > p.omega.val then none
         else (decodeRow (bvals input) start.val start.val (stop.val-start.val) Fips204.zeroPoly).map
           (fun bits => (hintsAt h row.val).push bits)) ⦄ := by
  split
  · rename_i hat
    have hlt : stop.val < start.val := hat
    simp [hlt]
  · rename_i hat
    have hge : ¬ stop.val < start.val := hat
    split
    · rename_i hbt
      have hgt : stop.val > p.omega.val := hbt
      simp [hge,hgt]
    · rename_i hbt
      have hle : ¬ stop.val > p.omega.val := hbt
      step as ⟨cur,put,hCur,hPut⟩
      have he : hintPoly cur = Fips204.zeroPoly := by
        rw [hCur,← getElem!_pos h.val row.val (by simpa using hr),hh]
      step with unpack_hint_row_spec input start stop cur (by omega) as ⟨valid,next,hSpec⟩
      refine ⟨?_,?_⟩
      · intro i hi hn
        rw [hPut,sampling.get_set h row next i (by simpa using hi)]
        simp [Ne.symm hn]
      · rw [he] at hSpec
        simp only [hge,hle,decide_false,Bool.false_or,Bool.false_eq_true,↓reduceIte]
        rw [← hSpec,hPut,append_hint h row next hr]
        cases valid <;> rfl

private theorem hints_loop (p : Params) (input : Slice U8) (h : HintVector) (start row : Usize)
    (valid : Bool) (hk : p.k.val ≤ 8) (hr : row.val ≤ p.k.val)
    (hl : p.omega.val+p.k.val ≤ input.length)
    (hz : ∀ i < p.k.val, row.val ≤ i → hintPoly h.val[i]! = Fips204.zeroPoly) :
    hint_bit_unpack_loop0 p input h start row valid ⦃ omega out stop success =>
      omega = p.omega ∧
      (if success then some (hintsAt out p.k.val,stop.val) else none) =
        (if valid then decodeRows (bvals input) p.omega.val start.val row.val (p.k.val-row.val)
          (hintsAt h row.val) else none) ⦄ := by
  unfold hint_bit_unpack_loop0
  split
  · rename_i hit
    cases valid
    · simp
    · simp only [↓reduceIte]
      have hi : row.val < p.k.val := hit
      step as ⟨atIndex,hIndex⟩
      step as ⟨last,hLast⟩
      step as ⟨endPos,hEnd⟩
      have hStop : endPos.val = rowLimit (bvals input) p.omega.val row.val := by
        have he := byte_eq input atIndex last (by scalar_tac) hLast
        rw [hEnd,U8.cast_Usize_val_eq,he,hIndex,rowLimit]
      step with hint_row_update p input h start endPos row (hz _ hi (by rfl)) (by omega) (by omega)
        as ⟨mid,ok1,hKeep,hStep⟩
      step as ⟨next,hNext⟩
      have hMid : ∀ i < p.k.val, next.val ≤ i → hintPoly mid.val[i]! = Fips204.zeroPoly := by
        intro i hi' hn
        rw [hKeep i (by omega) (by omega)]
        exact hz i hi' (by omega)
      step with hints_loop p input mid endPos next ok1 hk (by omega) hl hMid
        as ⟨om,out,stop,success,ho,hOut⟩
      refine ⟨ho,?_⟩
      rw [hOut,hNext, show p.k.val-row.val = (p.k.val-(row.val+1))+1 by omega, rows_succ]
      rw [hStop] at hStep ⊢
      have hB : (if ok1 then some (hintsAt mid (row.val+1)) else none).bind
          (fun v => decodeRows (bvals input) p.omega.val (rowLimit (bvals input) p.omega.val row.val)
            (row.val+1) (p.k.val-(row.val+1)) v) =
          (if ok1 then decodeRows (bvals input) p.omega.val (rowLimit (bvals input) p.omega.val row.val)
            (row.val+1) (p.k.val-(row.val+1)) (hintsAt mid (row.val+1)) else none) := by cases ok1 <;> rfl
      rw [← hB,hStep]
      dsimp only
      split
      · rfl
      · cases decodeRow (bvals input) start.val start.val
          (rowLimit (bvals input) p.omega.val row.val-start.val) Fips204.zeroPoly <;> rfl
  · rename_i hStop
    have he : row.val = p.k.val := by scalar_tac
    cases valid <;> simp [he,decodeRows]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

private def mapStep {α β : Type} (embed : α → β) : ForInStep α → ForInStep β
  | .yield x => .yield (embed x)
  | .done x => .done (embed x)

private theorem forIn_embed {α β γ : Type} (xs : List α) (s : β)
    (g : α → β → Option (ForInStep β)) (f : α → γ → Option (ForInStep γ)) (embed : β → γ)
    (h : ∀ i a, f i (embed a) = (g i a).map (mapStep embed)) :
    forIn xs (embed s) f = (forIn xs s g).map embed := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [List.forIn_cons,List.forIn_cons,h i s]
    cases hG : g i s with
    | none => rfl
    | some next =>
      cases next with
      | done state => rfl
      | yield state => exact ih state

private theorem decode_reference (ref : Fips204.Params) (bytes : List Nat) :
    Fips204.hintBitUnpack ref bytes = (do
      let (h,start) ← decodeRows bytes ref.omega 0 0 ref.k #[]
      if (Fips204.block bytes start (ref.omega-start)).all (· == 0) then some h else none : Option _) := by
  unfold Fips204.hintBitUnpack
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',List.getElem!_toArray]
  rw [forIn_embed (g := decodeStep bytes ref.omega) (embed := fun st => ((none : Option Fips204.Vector),st))]
  · rw [show ([:ref.k] : Std.Legacy.Range).size = ref.k by simp]
    change Option.bind ((decodeRows bytes ref.omega 0 0 ref.k #[]).map _) _ = _
    cases decodeRows bytes ref.omega 0 0 ref.k #[] with
    | none => rfl
    | some st =>
      obtain ⟨h,start⟩ := st
      change (if ((bytes.toArray.extract start ref.omega).any (· != 0)) then none else some h) =
        (if (Fips204.block bytes start (ref.omega-start)).all (· == 0) then some h else none)
      let rem := Fips204.block bytes start (ref.omega-start)
      have ha : (bytes.toArray.extract start ref.omega).any (· != 0) = !(rem.all (· == 0)) := by
        rw [← _root_.Array.any_toList]
        simp [rem,Fips204.block,List.not_all_eq_any_not,bne]
      rw [ha]
      cases rem.all (· == 0) <;> rfl
  · intro row st
    obtain ⟨h,start⟩ := st
    let rejected : Bool := (bytes[ref.omega+row]! < start || bytes[ref.omega+row]! > ref.omega)
    change (if rejected then _ else _) = Option.map _ (if rejected then _ else _)
    by_cases he : rejected = true
    · rw [ite_eq_left he,ite_eq_left he]
      rfl
    · rw [ite_eq_right he,ite_eq_right he]
      rw [show ([start:bytes[ref.omega+row]!] : Std.Legacy.Range).size =
        bytes[ref.omega+row]!-start by simp]
      rw [forIn_embed (g := rowStep bytes start) (embed := fun a => ((none : Option Fips204.Vector),a))]
      · dsimp only [rowLimit,Prod.fst,Prod.snd]
        change Option.bind ((decodeRow bytes start start (bytes[ref.omega+row]!-start) Fips204.zeroPoly).map _) _ = _
        cases decodeRow bytes start start (bytes[ref.omega+row]!-start) Fips204.zeroPoly <;> rfl
      · intro j a
        dsimp only [rowStep]
        split <;> rfl

/-- FIPS 204 Algorithm 21 enforces cumulative limits, strict row order
    and zero padding before returning the bitmap. -/
theorem hint_bit_unpack_spec (p : Params) (ref : Fips204.Params) (hp : p.Matches ref)
    (input : Slice U8) (h : HintVector) (hk : ref.k ≤ 8) (hl : input.length = ref.omega+ref.k)
    (hz : ∀ i < ref.k, hintPoly h.val[i]! = Fips204.zeroPoly) :
    hint_bit_unpack p input h ⦃ success out =>
      (if success then some (hintsAt out ref.k) else none) = Fips204.hintBitUnpack ref (bvals input) ⦄ := by
  have hK : p.k.val = ref.k := hp.1
  have hOmega : p.omega.val = ref.omega := hp.2.2.2.2.2.2.1
  unfold hint_bit_unpack
  step with hints_loop p input h 0#usize 0#usize true (by omega) (by simp) (by omega)
    (fun i hi _ => hz i (by omega)) as ⟨omega,mid,stop,ok1,ho,hOut⟩
  subst omega
  step with padding_loop p.omega input stop ok1 (by omega) as ⟨ok2,hResult⟩
  rw [decode_reference]
  have hR : (if ok1 then some (hintsAt mid ref.k,stop.val) else none) =
      decodeRows (bvals input) ref.omega 0 0 ref.k #[] := by
    simpa only [hK,hOmega,hintsAt,takeMapped,List.take_zero,List.map_nil,
      Nat.sub_zero,↓reduceIte] using hOut
  rw [← hR,hResult,hOmega]
  cases ok1 <;> rfl

end qum.mldsa.codec
