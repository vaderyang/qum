import QumProofs.Stream

open Aeneas Aeneas.Std Result
namespace qum.stream_core

abbrev IOError := core.io.error.Error
abbrev IOResult (α : Type) := core.result.Result α IOError
abbrev Status := core.result.Result Unit qum.Error

/-- Observable effects. A fault records the actual error object from the first
    failed operation. The flush count includes only successful calls. -/
structure Journal where
  bytes : List Nat
  fault : Option IOError
  flushes : Nat

def Journal.append (j : Journal) (p : List Nat) : Journal := { j with bytes := j.bytes ++ p }
def Journal.failed (j : Journal) (e : IOError) : Journal := { j with fault := some e }
def Journal.flushed (j : Journal) : Journal := { j with flushes := j.flushes + 1 }

/-- Laws of the individual I/O calls. A finite reader can choose *any*
    positive count up to the request and interrupt any finite number of times.
    Only the first n buffer bytes of a successful read are specified.
    A failing write_all can have accepted any prefix of its argument. -/
structure DeviceModel {D : Type} (d : Device D) where
  input : D → List Nat
  journal : D → Journal
  rank : D → Nat
  read : ∀ i (s : Slice U8), (journal i).fault = none → 0 < s.length →
    d.read i s ⦃ r i' t => t.length = s.length ∧
      match r with
      | .Failed e => journal i' = (journal i).failed e
      | .Interrupted => journal i' = journal i ∧ input i' = input i ∧ rank i' < rank i
      | .Count n => journal i' = journal i ∧ n.val ≤ s.length ∧ n.val ≤ (input i).length ∧
          (bvals t).take n.val = (input i).take n.val ∧ input i' = (input i).drop n.val ∧
          (n.val = 0 → input i = []) ∧ (0 < n.val → rank i' < rank i) ⦄
  write : ∀ i (s : Slice U8), (journal i).fault = none →
    d.write i s ⦃ r i' => input i' = input i ∧
      match r with
      | .Ok _ => journal i' = (journal i).append (bvals s)
      | .Err e => ∃ p tail, bvals s = p ++ tail ∧ journal i' = ((journal i).append p).failed e ⦄
  flush : ∀ i, (journal i).fault = none → d.flush i ⦃ r i' =>
      match r with
      | .Ok _ => journal i' = (journal i).flushed
      | .Err e => journal i' = (journal i).failed e ⦄

variable {D : Type} {d : Device D} (M : DeviceModel d)

/-- The meaning of read_full, including all observable effects on failure. -/
def Filled (data : List Nat) (j : Journal) (len : Nat) (r : IOResult Usize) (i : D) (s : Slice U8) :=
  s.length = len ∧ match r with
  | .Err e => M.journal i = j.failed e
  | .Ok n => M.journal i = j ∧ n.val = min len data.length ∧
      (bvals s).take n.val = data.take len ∧ M.input i = data.drop len

private theorem restore_suffix (buf t : Slice U8) (u : Nat) (hu : u ≤ buf.length)
    (ht : t.length = buf.length - u) :
    bvals (buf.setSlice! u t) = (bvals buf).take u ++ bvals t := by
  have h : t.val.length = buf.val.length - u := ht
  simp [bvals, Slice.setSlice!, List.setSlice!, h, show u + (buf.val.length - u) = buf.val.length by
    change u ≤ buf.val.length at hu; omega]

private theorem extend_prefix {a b data : List Nat} {u n : Nat}
    (hu : u ≤ a.length) (hp : a.take u = data.take u)
    (hn : b.take n = (data.drop u).take n) :
    (a.take u ++ b).take (u+n) = data.take (u+n) := by
  have hl : (a.take u).length = u := by simp [hu]
  have h := List.take_length_add_append (l₁ := a.take u) (l₂ := b) n
  rw [hl] at h
  rw [h, hp, hn, ← List.take_add]

private theorem read_loop_spec (i : D) (buf : Slice U8) (used len : Usize)
    (data : List Nat) (hu : used.val ≤ len.val) (hd : used.val ≤ data.length)
    (hl : buf.length = len.val) (hi : M.input i = data.drop used.val)
    (hp : (bvals buf).take used.val = data.take used.val) (hf : (M.journal i).fault = none) :
    read_full_loop d i buf used len ⦃ r i' t => Filled M data (M.journal i) len.val r i' t ⦄ := by
  unfold read_full_loop
  split
  · rename_i hlt
    have hlt' : used.val < len.val := hlt
    step as ⟨s, back, hs, hlen, hback⟩
    step with M.read i s hf (by omega) as ⟨r, i', t, ht, hr⟩
    have hbl : (back t).length = len.val := by rw [hback]; simpa using hl
    have hb : bvals (back t) = (bvals buf).take used.val ++ bvals t := by
      rw [hback]; apply restore_suffix <;> omega
    have hkeep : (bvals (back t)).take used.val = data.take used.val := by
      have hlen' : ((bvals buf).take used.val).length = used.val := by
        rw [List.length_take, bvals_length, Nat.min_eq_left (le_trans hu (le_of_eq hl.symm))]
      rw [hb, ← hp]
      simpa only [hlen'] using (List.take_append_length (l₁ := (bvals buf).take used.val) (l₂ := bvals t))
    cases r <;> simp only [WP.spec_ok]
    case Failed e => exact ⟨hbl, hr⟩
    case Interrupted =>
      obtain ⟨hj, hi', hrank⟩ := hr
      rw [← hj]
      apply read_loop_spec i' (back t) used len data hu hd hbl (hi'.trans hi) hkeep (by rw [hj]; exact hf)
    case Count n =>
      obtain ⟨hj, hns, hnd, hnt, hi', heof, hrank⟩ := hr
      split
      · rename_i hz
        have he := heof hz
        have he' : data.length = used.val := by
          have := congrArg List.length (hi.symm.trans he); simp at this; omega
        simp only [WP.spec_ok]
        refine ⟨hbl, hj, by omega, ?_, ?_⟩
        · rw [hkeep, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        · simp [hi', he, List.drop_of_length_le (show data.length ≤ len.val by omega)]
      · rename_i hn
        have hnpos : 0 < n.val := by cases hv : n.val <;> simp_all
        have hdecr := hrank hnpos
        have hu' : used.val + n.val ≤ len.val := by omega
        have hd' : used.val + n.val ≤ data.length := by rw [hi, List.length_drop] at hnd; omega
        step as ⟨next, hnext⟩
        rw [← hj]
        apply read_loop_spec i' (back t) next len data (by omega) (by omega) hbl _ _ (by rw [hj]; exact hf)
        · rw [hi', hi, List.drop_drop, hnext, Nat.add_comm]
        · rw [hb, hnext]
          apply extend_prefix (by rw [bvals_length]; exact le_trans hu (le_of_eq hl.symm)) hp
          rwa [← hi]
  · have heq : used.val = len.val := by have h := ‹¬used < len›; scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hl, rfl, by omega, heq ▸ hp, heq ▸ hi⟩
termination_by M.rank i
decreasing_by all_goals assumption

theorem read_full_spec (i : D) (buf : Slice U8) (hf : (M.journal i).fault = none) :
    read_full d i buf ⦃ r i' t => Filled M (M.input i) (M.journal i) buf.length r i' t ⦄ := by
  apply read_loop_spec M i buf 0#usize buf.len (M.input i) (by simp) (by simp) rfl
    (by simp) (by simp) hf

end qum.stream_core
