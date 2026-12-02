import QumProofs.ChaCha
open Aeneas Aeneas.Std Result

namespace qum.chacha

abbrev Batch := Array State 16#usize

/-- Reading a column gives one RFC state, in ordinary word order. -/
def column (s : Batch) (l : Nat) : RFC8439.State :=
  s.val.map fun row => row.val[l]!.bv

theorem column_word (s : Batch) (l w : Nat) (hw : w < 16) (hl : l < 16) :
    (column s l)[w]! = ((s.val[w]'(by simpa using hw)).val[l]'(by simpa using hl)).bv := by
  simp [column, getElem!_pos, hw, hl]

private theorem column_write (s : Batch) (w lane : Usize) (v : U32) (l : Nat)
    (hw : w.val < 16) (hl : lane.val < 16) :
    column (s.set w ((s.val[w.val]'(by simpa using hw)).set lane v)) l =
      if l = lane.val then (column s l).set w.val v.bv else column s l := by
  simp only [column, Array.set_val_eq, List.map_set, getElem!_set']
  by_cases h : l = lane.val
  · simp [h, hl]
  · simp only [h, false_and, ↓reduceIte]
    simpa only [column, List.getElem_map] using
      (@List.set_getElem_self _ (column s l) w.val (by simpa [column] using hw))

private theorem quarter_batch_loop_spec (s : Batch) (a b c d lane : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    quarter_batch_loop s a b c d lane ⦃ out => ∀ l < 16, column out l =
      if lane.val ≤ l then RFC8439.quarter (column s l) a.val b.val c.val d.val
      else column s l ⦄ := by
  unfold quarter_batch_loop
  split
  · rename_i h
    have hl : lane.val < 16 := by scalar_tac
    simp only [mix, lift, bind_ok]
    step*
    rw [out_post l l_post]
    have e : lane1.val = lane.val + 1 := by scalar_tac
    subst_vars
    simp only [column_write _ _ _ _ _ ha hl, column_write _ _ _ _ _ hb hl,
      column_write _ _ _ _ _ hc hl, column_write _ _ _ _ _ hd hl]
    by_cases he : l = lane.val
    · subst l
      simp only [↓reduceIte, e, Nat.not_succ_le_self, le_refl, RFC8439.quarter,
        column_word _ _ _ ha hl, column_word _ _ _ hb hl, column_word _ _ _ hc hl,
        column_word _ _ _ hd hl]
      rfl
    · simp only [he, ↓reduceIte, e, show (lane.val + 1 ≤ l) = (lane.val ≤ l) by apply propext; omega]
  · simp only [WP.spec_ok]; intro l hl
    rw [ite_eq_right (by scalar_tac)]
termination_by 16-lane.val
decreasing_by scalar_decr_tac

@[step] theorem quarter_batch_spec (s : Batch) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    quarter_batch s a b c d ⦃ out => ∀ l < 16, column out l =
      RFC8439.quarter (column s l) a.val b.val c.val d.val ⦄ := by
  simpa [quarter_batch] using quarter_batch_loop_spec s a b c d 0#usize ha hb hc hd

attribute [local irreducible] RFC8439.quarter

@[step] theorem double_round_batch_spec (s : Batch) :
    double_round_batch s ⦃ out => ∀ l < 16, column out l = RFC8439.doubleRound (column s l) ⦄ := by
  unfold double_round_batch
  step*
  rw [out_post l l_post, s7_post l l_post, s6_post l l_post, s5_post l l_post, s4_post l l_post,
    s3_post l l_post, s2_post l l_post, s1_post l l_post]
  rfl

theorem rounds_batch_spec (s : Batch) (i : I32) (hi : 0 ≤ i.val) (hb : i.val ≤ 10) :
    xor_batch_loop0 s i ⦃ out => ∀ l < 16,
      column out l = RFC8439.rounds (10-i.val.toNat) (column s l) ⦄ := by
  unfold xor_batch_loop0
  split
  · step with double_round_batch_spec as ⟨s', hs⟩
    step as ⟨i', hi'⟩
    step with rounds_batch_spec s' i' (by scalar_tac) (by scalar_tac) as ⟨t, ht⟩
    rename_i l hl
    rw [show 10-i.val.toNat = (10-i'.val.toNat)+1 by scalar_tac, RFC8439.rounds, ← hs l hl, ht l hl]
  · simp [show 10-i.val.toNat = 0 by scalar_tac, RFC8439.rounds]
termination_by 10-i.val.toNat
decreasing_by scalar_decr_tac

def laneBase (base : State) (l : Nat) : RFC8439.State :=
  (words base).set 12 ((words base)[12]! + BitVec.ofNat 32 l)

theorem laneBase_initial (base : State) (k n : RFC8439.Bytes) (ctr : Nat)
    (hb : words base = RFC8439.initial k n ctr) (l : Nat) :
    laneBase base l = RFC8439.initial k n (ctr+l) := by
  unfold laneBase
  rw [hb]
  change _ = (RFC8439.initial k n ctr).set 12 (BitVec.ofNat 32 (ctr+l))
  congr 1
  exact BitVec.ofNat_add_ofNat ctr l

@[step] theorem initial_word_spec (base : State) (w l : Usize) (hw : w.val < 16) :
    initial_word base w l ⦃ v => v.bv = (laneBase base l.val)[w.val]! ⦄ := by
  unfold initial_word laneBase
  rw [getElem!_set']
  simp only [words, List.length_map, Array.length_eq]
  split
  · subst w
    simp only [lift, bind_ok]
    step*
    subst_vars
    simp [getElem!_pos, UScalar.cast_bv_eq]
  · rename_i hn
    have hne : w.val ≠ 12 := fun h => hn (UScalar.eq_of_val_eq h)
    step*
    simp [getElem!_pos, *]

private def initialized (s : Batch) (base : State) (w lane : Nat) :=
  ∀ l < 16, ∀ i < 16, i < w ∨ (i = w ∧ l < lane) →
    (column s l)[i]! = (laneBase base l)[i]!

private theorem init_row_spec (s : Batch) (base : State) (w l : Usize)
    (hw : w.val < 16) (inv : initialized s base w.val l.val) :
    init_batch_loop0_loop0 s base w l ⦃ out => initialized out base (w.val+1) 0 ⦄ := by
  unfold init_batch_loop0_loop0
  split
  · rename_i hl
    have hlt : l.val < 16 := by scalar_tac
    step*
    case inv =>
      intro j hj i hi h
      simp only [index_mut_back_post, a1_post, a_post, column_write _ _ _ _ _ hw hlt]
      by_cases he : j = l.val
      · subst j
        simp only [↓reduceIte, getElem!_set', column, List.length_map, Array.length_eq]
        by_cases hwi : i = w.val
        · subst i; simpa [hw] using i_post
        · simpa [hwi, column] using inv _ hj i hi (by omega)
      · simp only [he, ↓reduceIte]
        exact inv _ hj i hi (by scalar_tac)
  · simp only [WP.spec_ok]
    intro j hj i hi h
    apply inv _ hj _ hi
    scalar_tac
termination_by 16-l.val
decreasing_by scalar_decr_tac

private theorem init_rows_spec (s : Batch) (base : State) (w : Usize)
    (inv : initialized s base w.val 0) :
    init_batch_loop0 s base w ⦃ out => ∀ l < 16, column out l = laneBase base l ⦄ := by
  unfold init_batch_loop0
  split
  · step with init_row_spec s base w 0#usize (by scalar_tac) inv as ⟨s', hs⟩
    step as ⟨w', hw⟩
    exact init_rows_spec s' base w' (by rwa [hw])
  · simp only [WP.spec_ok]
    intro l hl
    apply List.ext_getElem
    · simp [column, laneBase, words]
    · intro i hi hi'
      have h16 : i < 16 := by simpa [column] using hi
      simpa only [getElem!_pos (column s l) i hi, getElem!_pos (laneBase base l) i hi'] using
        inv l hl i h16 (Or.inl (by scalar_tac))
termination_by 16-w.val
decreasing_by scalar_decr_tac

theorem init_batch_spec (s : Batch) (base : State) :
    init_batch s base ⦃ out => ∀ l < 16, column out l = laneBase base l ⦄ := by
  apply init_rows_spec
  simp [initialized]

end qum.chacha
