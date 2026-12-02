import QumProofs.Stream
open Aeneas Aeneas.Std Result

namespace qum.v3

/-- A finite reader may choose any positive short read. Zero with a nonempty
    buffer denotes EOF. A failed read records its error in the reader state. -/
structure FiniteInput {I : Type} (d : Input I) where
  remaining : I → List Nat
  fault : I → Option Error
  read : ∀ i (s : Slice U8), fault i = none → 0 < s.length →
    d.read i s ⦃ r i' t => t.length = s.length ∧ match r with
      | .Err e => fault i' = some e
      | .Ok n => fault i' = none ∧ n.val ≤ s.length ∧ n.val ≤ (remaining i).length ∧
        (bvals t).take n.val = (remaining i).take n.val ∧ remaining i' = (remaining i).drop n.val ∧
        (n.val = 0 → remaining i = []) ⦄

variable {I : Type} {d : Input I} (M : FiniteInput d)

def Filled (data : List Nat) (len : Nat) (r : core.result.Result Usize Error) (i : I) (s : Slice U8) :=
  s.length = len ∧ match r with
    | .Err e => M.fault i = some e
    | .Ok n => M.fault i = none ∧ n.val = min len data.length ∧
      (bvals s).take n.val = data.take len ∧ M.remaining i = data.drop len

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
  rw [h,hp,hn,←List.take_add]

private theorem fill_from (i : I) (buf : Slice U8) (off : Usize) (len : Nat)
    (data : List Nat) (hu : off.val ≤ len) (hd : off.val ≤ data.length)
    (hl : buf.length = len) (hi : M.remaining i = data.drop off.val)
    (hp : (bvals buf).take off.val = data.take off.val) (hf : M.fault i = none) :
    fill_loop d i buf off ⦃ r i' t => Filled M data len r i' t ⦄ := by
  unfold fill_loop
  dsimp only
  split
  · have hlt : off.val < len := by scalar_tac
    step as ⟨s,back,hs,hlen,hback⟩
    step with M.read i s hf (by omega) as ⟨r,i',t,ht,hr⟩
    have backed : back t = buf.setSlice! off.val t.val := (Slice.eq_iff _ _).mpr (by simpa only [Slice.setSlice!_val] using hback t)
    have hbl : (back t).length = len := by rw [backed]; simpa using hl
    have hb : bvals (back t) = (bvals buf).take off.val ++ bvals t := by
      rw [backed]; apply restore_suffix <;> omega
    cases r <;> simp only [WP.spec_ok]
    case Err e => exact ⟨hbl,hr⟩
    case Ok n =>
      obtain ⟨noerr,hns,hnd,hnt,hi',heof⟩ := hr
      split
      · rename_i hz
        have he := heof (by rw [hz]; rfl)
        have he' : data.length = off.val := by
          have := congrArg List.length (hi.symm.trans he); simp at this; omega
        have hpre : ((bvals buf).take off.val).length = off.val := by
          rw [List.length_take,bvals_length,Nat.min_eq_left (by omega)]
        simp only [WP.spec_ok]
        refine ⟨hbl,noerr,by omega,?_,?_⟩
        · have htake := List.take_append_length (l₁ := (bvals buf).take off.val) (l₂ := bvals t)
          rw [hpre] at htake
          rw [hb,htake,hp,List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
        · simp [hi',he,List.drop_of_length_le (show data.length ≤ len by omega)]
      · rename_i hn
        have hpos : 0 < n.val := by cases hv : n.val <;> simp_all
        have hu' : off.val+n.val ≤ len := by omega
        have hd' : off.val+n.val ≤ data.length := by rw [hi,List.length_drop] at hnd; omega
        step as ⟨room,hroom⟩
        split
        · exfalso; scalar_tac
        · step as ⟨next,hnext⟩
          apply fill_from i' (back t) next len data (by omega) (by omega) hbl _ _ noerr
          · rw [hi',hi,List.drop_drop,hnext,Nat.add_comm]
          · rw [hb,hnext]
            apply extend_prefix (by rw [bvals_length]; omega) hp
            rwa [←hi]
  · have heq : off.val = len := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hl,hf,by omega,heq ▸ hp,heq ▸ hi⟩
termination_by len - off.val
decreasing_by omega

/-- Filling a v3 frame consumes the same prefix and leaves the same suffix
    for every fragmentation admitted by the input contract. -/
theorem fill_fragmented (i : I) (buf : Slice U8) (hf : M.fault i = none) :
    fill d i buf ⦃ r i' t => Filled M (M.remaining i) buf.length r i' t ⦄ := by
  apply fill_from M i buf 0#usize buf.length (M.remaining i) (by simp) (by simp) rfl
    (by simp) (by simp) hf


/-- An exact v3 field admits all its bytes in order or rejects truncation,
    independently of short-read boundaries. An input error is propagated. -/
theorem exact_fragmented (i : I) (buf : Slice U8) (hf : M.fault i = none) :
    exact d i buf ⦃ r i' t => t.length = buf.length ∧ match r with
      | .Ok _ => M.fault i' = none ∧ buf.length ≤ (M.remaining i).length ∧
          bvals t = (M.remaining i).take buf.length ∧ M.remaining i' = (M.remaining i).drop buf.length
      | .Err e => M.fault i' = some e ∨
          (e = .Format ∧ M.fault i' = none ∧ (M.remaining i).length < buf.length ∧ M.remaining i' = []) ⦄ := by
  unfold exact
  step with fill_fragmented M i buf hf as ⟨r,i',t,h⟩
  obtain ⟨hl,hr⟩ := h
  cases r with
  | Err e => simp only [WP.spec_ok]; exact ⟨hl,Or.inl hr⟩
  | Ok n =>
    obtain ⟨nf,hn,hp,hd⟩ := hr
    dsimp only
    split
    · rename_i he
      have he' : n.val = buf.length := by simpa [hl] using congrArg UScalar.val he
      have htl : (bvals t).length = n.val := by rw [bvals_length,hl,he']
      simp only [WP.spec_ok]
      exact ⟨hl,nf,by omega, by rwa [List.take_of_length_le (by omega)] at hp,hd⟩
    · have hn' : n.val ≠ t.length := by intro he; apply ‹n ≠ t.len›; exact UScalar.eq_of_val_eq he
      have short : (M.remaining i).length < buf.length := by omega
      simp only [WP.spec_ok]
      exact ⟨hl,Or.inr ⟨rfl,nf,short,hd.trans (List.drop_of_length_le (by omega))⟩⟩

end qum.v3
