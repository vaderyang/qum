import QumProofs.MldsaRejNtt
import QumProofs.MldsaParameters

open Aeneas Aeneas.Std Result

namespace qum.mldsa.sampling

open arith (Coefficients toPoly)

private abbrev Row := Array Coefficients 7#usize
private abbrev Matrix := Array Row 8#usize

def takeMapped {α β : Type} {n : Usize} (f : α → β) (a : Array α n) (len : Nat) : List β :=
  (a.val.take len).map f

private theorem prefix_succ {α β : Type} {n : Usize} (f : α → β) (a : Array α n)
    (i : Usize) (x : α) (h : i.val < n.val) :
    takeMapped f (a.set i x) (i.val+1) = takeMapped f a i.val ++ [f x] := by
  simp only [takeMapped, Array.set_val_eq]
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.getElem_set_self,
    List.take_set_of_le (le_refl _)]
  simp

theorem get_set {α : Type} [Inhabited α] {n : Usize} (a : Array α n)
    (i : Usize) (x : α) (j : Nat) (hj : j < n.val) :
    (a.set i x).val[j]! = if i.val = j then x else a.val[j]! := by
  rw [Array.set_val_eq, getElem!_pos _ j (by simpa using hj)]
  by_cases h : i.val = j
  · simp [h]
  · rw [List.getElem_set_ne h]
    simp [h, getElem!_pos a.val j (by simpa using hj)]

private theorem seed_prefix {n : Usize} (s : Array U8 n) (i : Usize) (x : U8) (k : Nat)
    (hi : k ≤ i.val) : (abytes (s.set i x)).take k = (abytes s).take k := by
  simp [abytes, Array.set_val_eq, List.map_set, List.take_set_of_le hi]

theorem copied_prefix {n : Usize} (dst : Array U8 n) (s after src : Slice U8)
    (back : Slice U8 → Array U8 n) (hs : s.val = dst.val) (hb : back = dst.from_slice)
    (hcopy : after.val = s.val.setSlice! 0 src.val) (hfit : src.length ≤ n.val) :
    (abytes (back after)).take src.length = bvals src := by
  have h := copy_into dst s after src 0 hs hcopy
  rw [hb, abytes_from_slice _ _ h.2, h.1, setSlice_eq _ _ _ (by simpa [bvals_length, abytes_length] using hfit)]
  simp [bvals_length]

private theorem seed_two (s : Array U8 34#usize) (row : Nat) (c : U8)
    (h : (abytes s).drop 33 = [row]) :
    abytes (s.set 32#usize c) = (abytes s).take 32 ++ [c.val,row] := by
  have hs : 32 < (abytes s).length := by simp [abytes_length]
  calc
    _ = (abytes s).set 32 c.val := by simp [abytes, Array.set_val_eq, List.map_set]
    _ = (abytes s).take 32 ++ c.val :: (abytes s).drop 33 := by
      conv_lhs => rw [← List.take_append_drop 32 (abytes s), List.set_append_right _ _ (by simp [abytes_length])]
      simp only [List.length_take, abytes_length]
      rw [show min 32 (34#usize).val = 32 by decide, Nat.sub_self,
        List.drop_eq_getElem_cons hs, List.set_cons_zero]
    _ = _ := by rw [h]

private theorem row_byte (s : Array U8 34#usize) (r : U8) :
    (abytes (s.set 33#usize r)).drop 33 = [r.val] := by
  rw [show abytes (s.set 33#usize r) = (abytes s).set 33 r.val by
    simp [abytes, Array.set_val_eq, List.map_set]]
  have hs : 33 < (abytes s).length := by simp [abytes_length]
  conv_lhs => rw [← List.take_append_drop 33 (abytes s), List.set_append_right _ _ (by simp [abytes_length])]
  simp only [List.length_take, abytes_length]
  rw [show min 33 (34#usize).val = 33 by decide, Nat.sub_self, List.drop_append_of_le_length (by simp [abytes_length])]
  rw [List.drop_eq_getElem_cons hs, List.set_cons_zero]
  have hd : (abytes s).drop (33+1) = [] := List.drop_eq_nil_of_le (by rw [abytes_length]; decide)
  rw [hd, List.drop_eq_nil_of_le (List.length_take_le _ _)]
  rfl

def matrixPrefix (a : Matrix) (cols rows : Nat) : List Fips204.Vector :=
  takeMapped (fun r => (takeMapped toPoly r cols).toArray) a rows

private def sampleEntry (rho : List Nat) (row col : Nat) : Option Fips204.Poly :=
  Fips204.rejNTTPoly (rho ++ [col,row])

private def sampleRow (rho : List Nat) (cols row : Nat) : Option Fips204.Vector :=
  ((List.range cols).mapM (sampleEntry rho row)).map List.toArray

private theorem inner_seed (s : Array U8 34#usize) (c : U8) :
    (abytes (s.set 32#usize c)).drop 33 = (abytes s).drop 33 := by
  simp [abytes, Array.set_val_eq, List.map_set, List.drop_set_of_lt (show 32 < 33 by decide)]

private theorem expand_a_cols (cols : Usize) (a : Matrix) (input : Array U8 34#usize)
    (row : Usize) (valid : Bool) (col : Usize) (hc : cols.val ≤ 7) (hr : row.val < 8)
    (hcol : col.val ≤ cols.val) (hseed : (abytes input).drop 33 = [row.val]) :
    expand_a_loop0_loop0 cols a input row valid col ⦃ out nextInput success =>
      (abytes nextInput).take 32 = (abytes input).take 32 ∧
      (∀ i, i ≠ row.val → i < 8 → out.val[i]! = a.val[i]!) ∧
      (if success then some (takeMapped toPoly out.val[row.val]! cols.val) else none) =
        (if valid then do
          let rest ← (List.range' col.val (cols.val-col.val)).mapM
            (sampleEntry ((abytes input).take 32) row.val)
          pure (takeMapped toPoly a.val[row.val]! col.val ++ rest)
        else none) ⦄ := by
  unfold expand_a_loop0_loop0
  split
  · rename_i hit
    cases valid
    · simp
    · simp only [↓reduceIte]
      have hi : col.val < cols.val := hit
      step as ⟨i, hi'⟩
      have hic : i.val = col.val := by rw [hi']; scalar_tac
      step as ⟨s, hs⟩
      have hpre : (abytes s).take 32 = (abytes input).take 32 := by
        rw [hs, seed_prefix _ _ _ _ (by decide)]
      have hrow : (abytes s).drop 33 = [row.val] := by rw [hs, inner_seed, hseed]
      have hm : abytes s = (abytes input).take 32 ++ [col.val,row.val] := by
        rw [hs, seed_two _ _ _ hseed, hic]
      step as ⟨aRow, putRow, haRow, hputRow⟩
      step as ⟨aPoly, putPoly, _, hputPoly⟩
      step with rej_ntt_poly_spec s aPoly as ⟨ok1, poly, hp⟩
      step as ⟨next, hn⟩
      have hput : putRow (putPoly poly) = a.set row (aRow.set col poly) := by rw [hputRow, hputPoly]
      step with expand_a_cols cols (putRow (putPoly poly)) s row ok1 next hc hr
        (by omega) hrow as ⟨out, input2, success, hPre', hOut, hSpec⟩
      refine ⟨hPre'.trans hpre, ?_, ?_⟩
      · intro j hj hlt
        rw [hOut j hj hlt, hput, get_set _ _ _ _ hlt]
        simp [Ne.symm hj]
      · have hc' : col.val < (7#usize).val := by scalar_tac
        rw [hSpec, hput, get_set _ _ _ _ hr, ite_eq_left rfl, hn,
          prefix_succ _ _ _ _ hc', hpre]
        have ha : aRow = a.val[row.val]! := by
          rw [getElem!_pos _ _ (by simpa using hr), haRow]
        rw [ha, show cols.val-col.val = (cols.val-(col.val+1))+1 by omega, List.range'_succ,
          List.mapM_cons]
        change _ = (_ : Option (List Fips204.Poly))
        rw [← show (if ok1 then some (toPoly poly) else none) =
          sampleEntry ((abytes input).take 32) row.val col.val by
            simpa [sampleEntry, hm] using hp]
        cases ok1
        · rfl
        · simp only [↓reduceIte]
          cases (List.range' (col.val+1) (cols.val-(col.val+1))).mapM
            (sampleEntry ((abytes input).take 32) row.val) <;> simp [List.append_assoc]
  · rename_i hout
    have he : col.val = cols.val := by scalar_tac
    cases valid <;> simp [he]
termination_by Usize.max - col.val
decreasing_by scalar_decr_tac

private theorem expand_a_rows (p : Params) (a : Matrix) (input : Array U8 34#usize)
    (row : Usize) (valid : Bool) (hk : p.k.val ≤ 8) (hl : p.l.val ≤ 7) (hr : row.val ≤ p.k.val) :
    expand_a_loop0 p a input row valid ⦃ success out =>
      (if success then some (matrixPrefix out p.l.val p.k.val) else none) =
        (if valid then do
          let rest ← (List.range' row.val (p.k.val-row.val)).mapM
            (sampleRow ((abytes input).take 32) p.l.val)
          pure (matrixPrefix a p.l.val row.val ++ rest)
        else none) ⦄ := by
  unfold expand_a_loop0
  split
  · rename_i hit
    cases valid
    · simp
    · simp only [↓reduceIte]
      have hi : row.val < p.k.val := hit
      have hi8 : row.val < 8 := by omega
      step as ⟨i, hi'⟩
      have hiv : i.val = row.val := by rw [hi']; scalar_tac
      step as ⟨s, hs⟩
      have hpre : (abytes s).take 32 = (abytes input).take 32 := by
        rw [hs, seed_prefix _ _ _ _ (by decide)]
      have hrow : (abytes s).drop 33 = [row.val] := by rw [hs, row_byte, hiv]
      step with expand_a_cols p.l a s row true 0#usize hl hi8 (by simp) hrow
        as ⟨mid, s1, ok1, hPre', hMid, hRow⟩
      step as ⟨next, hn⟩
      step with expand_a_rows p mid s1 next ok1 hk hl (by omega) as ⟨success, out, ho⟩
      have hprefix : takeMapped (fun r => (takeMapped toPoly r p.l.val).toArray) mid row.val =
          takeMapped (fun r => (takeMapped toPoly r p.l.val).toArray) a row.val := by
        unfold takeMapped
        congr 1
        apply List.ext_getElem
        · simp
        · intro j j1 j2
          rw [List.getElem_take, List.getElem_take]
          exact (getElem!_pos _ _ _).symm.trans
            ((hMid j (by simp at j1; omega) (by simp at j1; omega)).trans (getElem!_pos _ _ _))
      have hnew : matrixPrefix mid p.l.val (row.val+1) = matrixPrefix a p.l.val row.val ++
          [(takeMapped toPoly mid.val[row.val]! p.l.val).toArray] := by
        unfold matrixPrefix takeMapped at *
        rw [List.take_succ_eq_append_getElem (by simpa using hi8), List.map_append, hprefix]
        rw [getElem!_pos mid.val row.val (by simpa using hi8)]
        rfl
      rw [ho, hn, hnew, hPre', hpre,
        show p.k.val-row.val = (p.k.val-(row.val+1))+1 by omega, List.range'_succ, List.mapM_cons]
      have hSome : (if ok1 then some (takeMapped toPoly mid.val[row.val]! p.l.val) else none) =
          (List.range p.l.val).mapM (sampleEntry ((abytes input).take 32) row.val) := by
        simpa [takeMapped, hpre, List.range_eq_range'] using hRow
      unfold sampleRow
      rw [← hSome]
      cases ok1
      · rfl
      · simp only [↓reduceIte]
        cases (List.range' (row.val+1) (p.k.val-(row.val+1))).mapM
          ((fun i => ((List.range p.l.val).mapM (sampleEntry ((abytes input).take 32) i)).map List.toArray))
          <;> simp [List.append_assoc]
  · rename_i hh
    have he : row.val = p.k.val := by scalar_tac
    cases valid <;> simp [he]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

/-- Algorithm 32 expands the public seed in row-major order. -/
theorem expand_a_spec (p : Params) (q : Fips204.Params) (hp : p.Matches q)
    (rho : Slice U8) (a : Matrix) (hsize : rho.length = 32) (hk : q.k ≤ 8) (hl : q.l ≤ 7) :
    expand_a p rho a ⦃ success out =>
      (if success then some (matrixPrefix out p.l.val p.k.val).toArray else none) =
        Fips204.expandA q (bvals rho) ⦄ := by
  unfold expand_a
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, he⟩
  have hseed : (abytes (back s1)).take 32 = bvals rho := by
    simpa only [hsize] using copied_prefix _ s s1 rho back hs hb he (by simp [hsize])
  step with expand_a_rows p a (back s1) 0#usize true (by simpa [hp.1] using hk)
    (by simpa [hp.2.1] using hl) (by simp) as ⟨success, out, ho⟩
  let rows := (List.range q.k).mapM (sampleRow (bvals rho) q.l)
  have hFips : Fips204.expandA q (bvals rho) = rows.map List.toArray := by
    unfold Fips204.expandA rows sampleRow
    simp only [Option.map_eq_bind]
    rfl
  have hRest : (do
      let rest ← rows
      pure (matrixPrefix a q.l 0 ++ rest) : Option _) = rows := by cases rows <;> rfl
  simp only [hseed, hp.1, hp.2.1, Nat.sub_zero, ↓reduceIte, ← List.range_eq_range'] at ho
  change _ = (do let rest ← rows; pure (matrixPrefix a q.l 0 ++ rest) : Option _) at ho
  rw [hRest] at ho
  rw [hp.1, hp.2.1, hFips, ← ho]
  cases success <;> rfl

private abbrev Vector := Array Coefficients 8#usize

private def sampleSecret (eta : Nat) (seed : List Nat) (i : Nat) : Option Fips204.Poly :=
  Fips204.rejBoundedPoly eta (seed ++ Fips204.intToBytes 2 i)

private theorem secret_seed (s : Array U8 66#usize) (i : U8) (j : Nat) (hi : i.val = j)
    (hj : j < 256) (h : (abytes s).drop 65 = [0]) :
    abytes (s.set 64#usize i) = (abytes s).take 64 ++ Fips204.intToBytes 2 j := by
  have hs : 64 < (abytes s).length := by simp [abytes_length]
  calc
    _ = (abytes s).set 64 i.val := by simp [abytes, Array.set_val_eq, List.map_set]
    _ = (abytes s).take 64 ++ i.val :: (abytes s).drop 65 := by
      conv_lhs => rw [← List.take_append_drop 64 (abytes s), List.set_append_right _ _ (by simp [abytes_length])]
      simp only [List.length_take, abytes_length]
      rw [show min 64 (66#usize).val = 64 by decide, Nat.sub_self, List.drop_eq_getElem_cons hs,
        List.set_cons_zero]
    _ = _ := by
      rw [h, hi]
      simp [Fips204.intToBytes, show List.range 2 = [0,1] by decide, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt hj, show j / 256 = 0 by omega]

private theorem secret_suffix (s : Array U8 66#usize) (i : U8) :
    (abytes (s.set 64#usize i)).drop 65 = (abytes s).drop 65 := by
  simp [abytes, Array.set_val_eq, List.map_set, List.drop_set_of_lt (show 64 < 65 by decide)]

private def secretsFrom (eta : Nat) (seed : List Nat) (v : Vector) (start limit off : Nat)
    (valid : Bool) : Option (List Fips204.Poly) :=
  if valid then do
    let rest ← (List.range' (off+start) (limit-start)).mapM (sampleSecret eta seed)
    pure (takeMapped toPoly v start ++ rest)
  else none

private theorem secret_cons (v : Vector) (i : Usize) (poly : Coefficients)
    (pos limit off eta : Nat) (seed : List Nat) (hpos : pos = i.val)
    (h : pos < limit) (hb : i.val < (8#usize).val) (success : Bool)
    (hp : (if success then some (toPoly poly) else none) = sampleSecret eta seed (off+pos)) :
    secretsFrom eta seed (v.set i poly) (pos+1) limit off success =
      secretsFrom eta seed v pos limit off true := by
  unfold secretsFrom
  rw [show limit-pos = (limit-(pos+1))+1 by omega, List.range'_succ, List.mapM_cons, ← hp]
  have hprefix : takeMapped toPoly (v.set i poly) (pos+1) =
      takeMapped toPoly v pos ++ [toPoly poly] := by rw [hpos, prefix_succ _ _ _ _ hb]
  rw [hprefix, show off+pos+1 = off+(pos+1) by omega]
  cases success
  · rfl
  · simp only [↓reduceIte]
    cases (List.range' (off+(pos+1)) (limit-(pos+1))).mapM (sampleSecret eta seed) <;>
      simp [List.append_assoc]

private theorem expand_s_first (p : Params) (s1 : Vector) (input : Array U8 66#usize)
    (row : Usize) (valid : Bool) (hl : p.l.val ≤ 7) (hrow : row.val ≤ p.l.val)
    (heta : p.eta.val = 2 ∨ p.eta.val = 4) (hSeed : (abytes input).drop 65 = [0]) :
    expand_s_loop0 p s1 input row valid ⦃ k l eta out nextInput success =>
      k = p.k ∧ l = p.l ∧ eta = p.eta ∧
      (abytes nextInput).drop 65 = [0] ∧ (abytes nextInput).take 64 = (abytes input).take 64 ∧
      (if success then some (takeMapped toPoly out p.l.val) else none) =
        secretsFrom p.eta.val ((abytes input).take 64) s1 row.val p.l.val 0 valid ⦄ := by
  unfold expand_s_loop0
  split
  · rename_i hit
    cases valid
    · simp [secretsFrom, hSeed]
    · simp only [↓reduceIte]
      have hi : row.val < p.l.val := hit
      step as ⟨i, hi'⟩
      have hiv : i.val = row.val := by rw [hi']; scalar_tac
      step as ⟨s, hs⟩
      have hsuf : (abytes s).drop 65 = [0] := by rw [hs, secret_suffix, hSeed]
      have hpre : (abytes s).take 64 = (abytes input).take 64 := by rw [hs, seed_prefix _ _ _ _ (by decide)]
      have hm : abytes s = (abytes input).take 64 ++ Fips204.intToBytes 2 row.val := by
        rw [hs, secret_seed _ _ _ hiv (by omega) hSeed]
      step as ⟨poly, put, _, hp⟩
      step with rej_bounded_poly_spec s p.eta poly heta as ⟨success, p1, hP⟩
      step as ⟨next, hn⟩
      step with expand_s_first p (put p1) s next success hl (by omega) heta hsuf
        as ⟨k,l,e,out,sf,accepted,hk,hl',he,hSuf,hPre,hOut⟩
      refine ⟨hk,hl',he,hSuf,hPre.trans hpre,?_⟩
      rw [hOut, hp, hn, hpre]
      exact secret_cons s1 row p1 _ _ 0 _ _ rfl hi (by scalar_tac) success
        (by simpa [sampleSecret, hm] using hP)
  · rename_i hstop
    have he : row.val = p.l.val := by scalar_tac
    cases valid <;> simp [secretsFrom, he, hSeed]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

private theorem expand_s_second (k l : Usize) (eta : U32) (s2 : Vector) (input : Array U8 66#usize)
    (row : Usize) (valid : Bool) (hk : k.val ≤ 8) (hl : l.val ≤ 7) (hrow : row.val ≤ k.val)
    (heta : eta.val = 2 ∨ eta.val = 4) (hSeed : (abytes input).drop 65 = [0]) :
    expand_s_loop1 k l eta s2 input row valid ⦃ out _ success =>
      (if success then some (takeMapped toPoly out k.val) else none) =
        secretsFrom eta.val ((abytes input).take 64) s2 row.val k.val l.val valid ⦄ := by
  unfold expand_s_loop1
  split
  · rename_i hit
    cases valid
    · simp [secretsFrom]
    · simp only [↓reduceIte]
      have hi : row.val < k.val := hit
      step as ⟨j, hj⟩
      step as ⟨i, hi'⟩
      have hiv : i.val = l.val + row.val := by rw [hi', ← hj]; scalar_tac
      step as ⟨s, hs⟩
      have hsuf : (abytes s).drop 65 = [0] := by rw [hs, secret_suffix, hSeed]
      have hpre : (abytes s).take 64 = (abytes input).take 64 := by rw [hs, seed_prefix _ _ _ _ (by decide)]
      have hm : abytes s = (abytes input).take 64 ++ Fips204.intToBytes 2 (l.val+row.val) := by
        rw [hs, secret_seed _ _ _ hiv (by omega) hSeed]
      step as ⟨poly, put, _, hp⟩
      step with rej_bounded_poly_spec s eta poly heta as ⟨success, p1, hP⟩
      step as ⟨next, hn⟩
      step with expand_s_second k l eta (put p1) s next success hk hl (by omega) heta hsuf
        as ⟨out, _, accepted, hOut⟩
      rw [hOut, hp, hn, hpre]
      exact secret_cons s2 row p1 _ _ l.val _ _ rfl hi (by scalar_tac) success
        (by simpa [sampleSecret, hm] using hP)
  · rename_i hstop
    have he : row.val = k.val := by scalar_tac
    cases valid <;> simp [secretsFrom, he]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

/-- Algorithm 33 samples both short secret vectors and detects exhausted streams. -/
theorem expand_s_spec (p : Params) (q : Fips204.Params) (hp : p.Matches q)
    (seed : Slice U8) (a b : Vector) (hsize : seed.length = 64) (hk : q.k ≤ 8) (hl : q.l ≤ 7)
    (heta : q.eta = 2 ∨ q.eta = 4) :
    expand_s p seed a b ⦃ success s1 s2 =>
      (if success then some ((takeMapped toPoly s1 p.l.val).toArray,
        (takeMapped toPoly s2 p.k.val).toArray) else none) = Fips204.expandS q (bvals seed) ⦄ := by
  unfold expand_s
  let init := Array.repeat 66#usize 0#u8
  step as ⟨s, back, hs, hb⟩
  step as ⟨s1, he⟩
  have hw := copy_into init s s1 seed 0 hs he
  have hInit : abytes (back s1) = bvals seed ++ [0,0] := by
    rw [hb, abytes_from_slice _ _ hw.2, hw.1, setSlice_eq _ _ _
      (by simp [bvals_length, abytes_length, hsize])]
    simp [abytes_repeat, bvals_length, hsize, init]
  have hSeed : (abytes (back s1)).take 64 = bvals seed := by
    rw [hInit, List.take_left' (by simp [bvals_length, hsize])]
  have hSuf : (abytes (back s1)).drop 65 = [0] := by
    rw [hInit, List.drop_append]
    simp [bvals_length, hsize]
  have hEta : p.eta.val = 2 ∨ p.eta.val = 4 := by simpa only [hp.2.2.1] using heta
  have hK : p.k.val ≤ 8 := by simpa only [hp.1] using hk
  have hL : p.l.val ≤ 7 := by simpa only [hp.2.1] using hl
  step with expand_s_first p a (back s1) 0#usize true hL (by simp) hEta hSuf
    as ⟨k,l,e,v1,next,ok1,hk',hl',he',hSuf',hSeed',h1⟩
  subst k l e
  step with expand_s_second p.k p.l p.eta b next 0#usize ok1 hK hL (by simp) hEta hSuf'
    as ⟨v2, buf, ok2, h2⟩
  step
  step
  have h₁ : (if ok1 then some (takeMapped toPoly v1 p.l.val) else none) =
      (List.range q.l).mapM (sampleSecret q.eta (bvals seed)) := by
    simpa [secretsFrom, takeMapped, hSeed, hp.2.1, hp.2.2.1, List.range_eq_range'] using h1
  have h₂ : (if ok2 then some (takeMapped toPoly v2 p.k.val) else none) =
      if ok1 then ((List.range' q.l q.k).mapM (sampleSecret q.eta (bvals seed))) else none := by
    simpa [secretsFrom, takeMapped, hSeed', hSeed, hp.1, hp.2.1, hp.2.2.1] using h2
  unfold Fips204.expandS
  change _ = (do
    let ss ← (List.range q.l).mapM (sampleSecret q.eta (bvals seed))
    let tt ← (List.range' q.l q.k).mapM (sampleSecret q.eta (bvals seed))
    pure (ss.toArray, tt.toArray) : Option _)
  rw [← h₁]
  cases ok1
  · cases ok2 <;> simp at h₂ ⊢
  · simp only [↓reduceIte] at h₂ ⊢
    rw [← h₂]
    cases ok2 <;> rfl

end qum.mldsa.sampling
