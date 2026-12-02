import QumProofs.KeccakSponge

open Aeneas Aeneas.Std Result

namespace qum.keccak.Parts

def absorbPrefix (r : Usize) (hr : 0 < r.val) (state : Fips202.State) (xs : List Nat) : Fips202.State × List Nat :=
  if _h : r.val ≤ xs.length then absorbPrefix r hr (absorbStep xs r.val state 0) (xs.drop r.val)
  else (state, xs)
termination_by xs.length
decreasing_by simp; omega

theorem same_block {r : Usize} (s : Fips202.State) (xs ys : List Nat) (i j : Nat)
    (h : ∀ k < r.val, xs[i*r.val+k]! = ys[j*r.val+k]!) :
    absorbStep xs r.val s i = absorbStep ys r.val s j := by
  unfold absorbStep
  apply congrArg Fips202.keccakF1600
  apply fold_congr_mem
  intro k hk a
  have hk' : k < r.val := by simpa using hk
  simp only [mixByte, h k hk']

theorem append_block {r : Usize} (s : Fips202.State) (xs ys : List Nat) (h : r.val ≤ xs.length) :
    absorbStep (xs ++ ys) r.val s 0 = absorbStep xs r.val s 0 := by
  apply same_block (r := r)
  intro i hi
  simpa using getElem!_append_left' xs ys i (by omega)

theorem absorbPrefix_append {r : Usize} (hr : 0 < r.val) (s : Fips202.State) (xs ys : List Nat) :
    absorbPrefix r hr s (xs ++ ys) =
      absorbPrefix r hr (absorbPrefix r hr s xs).1 ((absorbPrefix r hr s xs).2 ++ ys) := by
  conv_lhs => rw [absorbPrefix]
  by_cases hx : r.val ≤ xs.length
  · have hxy : r.val ≤ (xs ++ ys).length := by simp; omega
    simp only [hxy, ↓reduceDIte, append_block _ _ _ hx, List.drop_append_of_le_length hx]
    have h : absorbPrefix r hr s xs = absorbPrefix r hr (absorbStep xs r.val s 0) (xs.drop r.val) := by
      conv_lhs => rw [absorbPrefix, dite_eq_left hx]
    rw [h, absorbPrefix_append hr (absorbStep xs r.val s 0) (xs.drop r.val) ys]
  · have h : absorbPrefix r hr s xs = (s,xs) := by rw [absorbPrefix, dite_eq_right hx]
    rw [h, ← absorbPrefix]
termination_by xs.length
decreasing_by simp; omega

theorem absorbPrefix_length {r : Usize} (hr : 0 < r.val) (s : Fips202.State) (xs : List Nat) :
    (absorbPrefix r hr s xs).2.length = xs.length % r.val := by
  rw [absorbPrefix]
  split
  · rw [absorbPrefix_length, List.length_drop]
    exact (Nat.mod_eq_sub_mod (by assumption)).symm
  · rename_i h
    change xs.length = xs.length % r.val
    exact (Nat.mod_eq_of_lt (by omega)).symm
termination_by xs.length
decreasing_by simp; omega

theorem absorbPrefix_fold {r : Usize} (hr : 0 < r.val) (s : Fips202.State) (xs : List Nat) :
    (absorbPrefix r hr s xs).1 = (List.range' 0 (xs.length / r.val)).foldl (absorbStep xs r.val) s := by
  rw [absorbPrefix]
  split
  · rename_i hx
    rw [absorbPrefix_fold, show xs.length/r.val = ((xs.drop r.val).length/r.val)+1 by simp only [List.length_drop]; exact Nat.div_eq_sub_div hr hx,
      List.range'_succ, List.foldl_cons]
    rw [show 0 + 1 = 1 by rfl, show 1 = 0 + 1 by rfl, List.range'_succ_left, List.foldl_map]
    apply fold_congr_mem
    intro i _ a
    apply same_block (r := r)
    intro j _
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    rw [show r.val + (i*r.val+j) = (i+1)*r.val+j by rw [Nat.add_mul, Nat.one_mul]; omega]
  · rename_i hx
    simp [Nat.div_eq_of_lt (by omega : xs.length < r.val)]
termination_by xs.length
decreasing_by simp; omega

theorem used_bytes {r : Usize} (tail : Array U8 r) (n : Nat) (h : n < r.val) :
    ((abytes tail).take n).length = n := by simp [List.length_take, abytes_length, Nat.min_eq_left (by omega : n ≤ r.val)]

theorem absorb_part_loop_spec {r : Usize} (hr : 0 < r.val) (hm : r.val ≤ 200) (state : State) (tail : Array U8 r)
    (used : Usize) (input : Slice U8) (pos : Usize)
    (hu : used.val < r.val) (hp : pos.val ≤ input.length)
    (ht : (abytes tail).drop used.val = List.replicate (r.val-used.val) 0) :
    let bytes := (abytes tail).take used.val ++ (bvals input).drop pos.val
    let expected := absorbPrefix r hr (lanes state) bytes
    absorb_part_loop state tail used input pos ⦃ u s buf =>
      u.val = expected.2.length ∧ u.val < r.val ∧ lanes s = expected.1 ∧
      abytes buf = expected.2 ++ List.replicate (r.val-u.val) 0 ⦄ := by
  dsimp only
  unfold absorb_part_loop
  dsimp only
  split
  · rename_i hlt
    have hpos : pos.val < input.length := by scalar_tac
    step as ⟨space, hSpace⟩
    step as ⟨left, hLeft⟩
    step as ⟨count, hCount⟩
    have hc : count.val = min (r.val-used.val) (input.length-pos.val) := by scalar_tac
    have hFit : used.val + count.val ≤ r.val := by omega
    obtain ⟨hPositive, hBound⟩ : 0 < count.val ∧ pos.val + count.val ≤ input.length := by omega
    step as ⟨dst, back, hd, hb⟩
    step as ⟨endPos, he⟩
    have hDecrease : input.length - endPos.val < input.length - pos.val := by omega
    step as ⟨src, hsrc, hsrcLen⟩
    have hdLen : dst.length = r.val := by rw [Slice.length, hd, Array.length_eq]
    have hsLen : src.length = count.val := by rw [hsrcLen, he]; omega
    step with copy_bytes_spec dst used src (by omega) as ⟨copied, hcopy⟩
    step as ⟨used1, hu1⟩
    let data := (abytes tail).take used.val ++ (bvals input).drop pos.val
    let start := (abytes tail).take used.val ++ ((bvals input).drop pos.val).take count.val
    have hstart : start.length = used1.val := by
      simp only [start, List.length_append, used_bytes tail _ hu, List.length_take, List.length_drop,
        bvals_length, Nat.min_eq_left (by omega : count.val ≤ input.length - pos.val), hu1]
    have hdata : data = start ++ (bvals input).drop endPos.val := by
      rw [show endPos.val = count.val + pos.val by omega, ← List.drop_drop]
      simp [data, start, List.append_assoc]
    have hwrite : abytes (back copied) = start ++ List.replicate (r.val-used1.val) 0 := by
      have h := copy_into _ dst copied src used.val hd hcopy
      rw [hb, abytes_from_slice _ _ h.2, h.1, setSlice_eq _ _ _ (by
        rw [abytes_length, bvals_length, hsLen]; exact hFit)]
      have hs : bvals src = ((bvals input).drop pos.val).take count.val := by
        simp [bvals, hsrc, List.slice, List.map_drop, List.map_take, he]
      rw [bvals_length, hsLen, ← List.drop_drop, ht, List.drop_replicate, hu1,
        show r.val - used.val - count.val = r.val - (used.val + count.val) by omega,
        hs]
    split
    · rename_i hfull
      have hfull' : used1.val = r.val := congrArg UScalar.val hfull
      step as ⟨block, hBlock⟩
      have hlen : block.length = r.val := by rw [hBlock]; simp
      have hbytes : bvals block = start := by rw [hBlock, bvals_to_slice, hwrite]; simp [hfull']
      step with block_spec state block (by omega) data r.val 0 hlen (by
        intro i hi
        rw [hbytes, hdata]
        simpa using (getElem!_append_left' start ((bvals input).drop endPos.val) i (by omega)).symm)
        as ⟨s, hs⟩
      step as ⟨w, put, hW, hput⟩
      have hwipe : primitives.wipe_bytes w ⦃ wiped => wiped.val = List.replicate r.val 0#u8 ⦄ := by
        simp [primitives.wipe_bytes, hW]
      step with hwipe as ⟨wiped, hwiped⟩
      let zero := put wiped
      have hz : abytes zero = List.replicate r.val 0 := by
        rw [show zero = put wiped by rfl, hput, abytes_from_slice _ _]
        · simp [bvals, hwiped]
        · simp [hwiped]
      step with absorb_part_loop_spec hr hm s zero 0#usize input endPos (by simpa using hr)
        (by omega) (by simp [hz]) as ⟨u, out, buf, hU, hu', hOut, hbuf⟩
      have hstep : absorbPrefix r hr (lanes state) data =
          absorbPrefix r hr (lanes s) ((bvals input).drop endPos.val) := by
        rw [absorbPrefix]
        have hL : r.val ≤ data.length := by rw [hdata]; simp; omega
        simp only [hL, ↓reduceDIte, hs]
        rw [show data.drop r.val = (bvals input).drop endPos.val by
          rw [hdata, ← show start.length = r.val by omega]; simp]
      simpa [data, hstep] using And.intro hU (And.intro hu' (And.intro hOut hbuf))
    · rename_i hnot
      have hlt' : used1.val < r.val := by scalar_tac
      have hfinish : endPos.val = input.length := by omega
      have hzeros : (abytes (back copied)).drop used1.val = List.replicate (r.val-used1.val) 0 := by
        rw [hwrite, ← hstart, List.drop_left]
      step with absorb_part_loop_spec hr hm state (back copied) used1 input endPos hlt'
        (by omega) hzeros as ⟨u, out, buf, heq, hu', hs, hb'⟩
      have he' : (abytes (back copied)).take used1.val ++ (bvals input).drop endPos.val = data := by
        rw [hwrite, List.take_left' hstart, ← hdata]
      simpa only [he'] using And.intro heq (And.intro hu' (And.intro hs hb'))
  · have he : pos.val = input.length := by scalar_tac
    have hdrop : (bvals input).drop pos.val = [] := List.drop_eq_nil_of_le (by simp [he, bvals_length])
    simp only [hdrop, List.append_nil, WP.spec_ok]
    rw [absorbPrefix, dite_eq_right (by rw [used_bytes _ _ hu]; omega)]
    exact ⟨used_bytes _ _ hu |>.symm, hu, rfl, by rw [← ht, List.take_append_drop]⟩
termination_by input.length - pos.val
decreasing_by all_goals (simp_wf; assumption)

theorem absorb_part_spec {r : Usize} (hr : 0 < r.val) (hm : r.val ≤ 200) (state : State) (tail : Array U8 r)
    (used : Usize) (input : Slice U8) (pending : List Nat) (hu : used.val = pending.length)
    (hmin : used.val < r.val) (ht : abytes tail = pending ++ List.replicate (r.val-used.val) 0) :
    let expected := absorbPrefix r hr (lanes state) (pending ++ bvals input)
    absorb_part state tail used input ⦃ u s buf =>
      u.val = expected.2.length ∧ u.val < r.val ∧ lanes s = expected.1 ∧
      abytes buf = expected.2 ++ List.replicate (r.val-u.val) 0 ⦄ := by
  have hd : (abytes tail).drop used.val = List.replicate (r.val-used.val) 0 := by
    rw [ht, List.drop_left' hu.symm]
  have hp : (abytes tail).take used.val = pending := by rw [ht, List.take_left' hu.symm]
  simpa only [absorb_part, hp, show (0#usize).val = 0 by rfl, List.drop_zero] using
    absorb_part_loop_spec hr hm state tail used input 0#usize hmin (by simp) hd

theorem mark_last (xs : List Nat) (d : Nat) :
    ((xs ++ [d]).set xs.length ((xs ++ [d])[xs.length]! ||| 128)) =
      xs ++ [d ||| 128] := by simp

theorem finalize_buffer {r : Usize} (d : Nat) (xs : List Nat) (hx : xs.length < r.val) :
    let buf := (xs ++ List.replicate (r.val-xs.length) 0).set xs.length d
    buf.set (r.val-1) (buf[(r.val-1)]! ||| 128) = xs ++ pad (r.val-xs.length) d := by
  dsimp only
  rw [show r.val-xs.length = ((r.val-1)-xs.length)+1 by omega, List.replicate_succ,
    List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]
  by_cases h : xs.length = (r.val-1)
  · simp only [h, Nat.sub_self, List.replicate_zero, Nat.zero_add]
    rw [← h, mark_last]
    simp [pad]
  · let base := xs ++ d :: List.replicate ((r.val-2)-xs.length) 0
    have hl : base.length = (r.val-1) := by simp [base]; omega
    have he : xs ++ d :: List.replicate ((r.val-1)-xs.length) 0 = base ++ [0] := by
      rw [show (r.val-1)-xs.length = ((r.val-2)-xs.length)+1 by omega, List.replicate_add]
      simp [base]
    rw [he, ← hl, mark_last]
    simp [base, pad, show r.val - 2 - xs.length = r.val - xs.length - 2 by omega]

theorem absorbPrefix_finish {r : Usize} (hr : 0 < r.val) (d : Nat) (msg : List Nat) (s : Fips202.State) (buf : List Nat)
    (h : absorbPrefix r hr (_root_.Array.replicate 25 0) msg = (s,buf)) :
    absorbStep (buf ++ pad (r.val-buf.length) d) r.val s 0 = Fips202.absorb r.val d msg := by
  have hl := absorbPrefix_length hr (_root_.Array.replicate 25 0) msg
  rw [h] at hl
  change buf.length = msg.length % r.val at hl
  let suffixBytes := pad (r.val-msg.length % r.val) d
  have hp : (buf ++ suffixBytes).length = r.val := by
    have hh := padded_length r.val buf.length d hr
    have hless : buf.length < r.val := hl.trans_lt (Nat.mod_lt _ hr)
    have hmod := Nat.mod_eq_of_lt hless
    have hdiv := Nat.div_eq_of_lt hless
    simpa [suffixBytes, ← hl, hmod, hdiv] using hh
  have he := absorbPrefix_append hr (_root_.Array.replicate 25 0) msg suffixBytes
  rw [h] at he
  change absorbPrefix r hr _ (msg ++ suffixBytes) = absorbPrefix r hr s (buf ++ suffixBytes) at he
  have hm : (absorbPrefix r hr s (buf ++ suffixBytes)).1 = absorbStep (buf ++ suffixBytes) r.val s 0 := by
    rw [absorbPrefix_fold, hp, Nat.div_self hr]
    rfl
  rw [hl]
  calc
    _ = (absorbPrefix r hr (_root_.Array.replicate 25 0) (msg ++ suffixBytes)).1 := by rw [he, hm]
    _ = _ := by rw [absorbPrefix_fold, spec_absorb_fold]

end qum.keccak.Parts
