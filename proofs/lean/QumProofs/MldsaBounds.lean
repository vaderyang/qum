import QumProofs.MldsaExpand

open Aeneas Aeneas.Std Result

namespace Fips204

theorem modQ_lt (x : Int) : modQ x < q := by
  have hq : 0 < (q : Int) := by decide
  have h := Int.emod_lt_of_pos x hq
  unfold modQ
  omega

theorem centered_modQ (x : Int) (h₁ : -(q / 2 : Nat) ≤ x) (h₂ : x ≤ (q / 2 : Nat)) :
    centeredMod q (modQ x) = x := by
  have hq : q = 8380417 := rfl
  change -4190208 ≤ x at h₁
  change x ≤ 4190208 at h₂
  have hl : modQ x < q := modQ_lt _
  unfold centeredMod
  rw [Nat.mod_eq_of_lt hl]
  by_cases hx : 0 ≤ x
  · have h : x % (q : Int) = x := Int.emod_eq_of_lt hx (by rw [hq] at *; omega)
    simp only [modQ, h]
    rw [ite_eq_right (by omega)]
    omega
  · have h : x % (q : Int) = x+q := by
      rw [← Int.add_emod_right x q, Int.emod_eq_of_lt] <;> rw [hq] at * <;> omega
    simp only [modQ, h]
    rw [ite_eq_left (by rw [hq] at *; omega)]
    omega

theorem power2Round_fit (x : Nat) (hx : x < q) :
    (power2Round x).1 < 1024 ∧ modQ (power2Round x).2 < q ∧
    0 ≤ 4096 - centeredMod q (modQ (power2Round x).2) ∧
    4096 - centeredMod q (modQ (power2Round x).2) < 8192 := by
  have hq : q = 8380417 := rfl
  have hLow : -4096 < (power2Round x).2 ∧ (power2Round x).2 ≤ 4096 := by
    unfold power2Round centeredMod
    dsimp only
    split <;> omega
  have hHigh : (power2Round x).1 < 1024 := by
    rw [qum.mldsa.arith.round8192]
    rw [hq] at hx
    omega
  refine ⟨hHigh, modQ_lt _, ?_, ?_⟩ <;>
    rw [centered_modQ _ (by rw [hq]; omega) (by rw [hq]; omega)] <;> omega

private theorem takePoly_entries (xs : List Nat) (v : Poly) (h : takePoly xs = some v) :
    ∀ y ∈ v.toList, y ∈ xs := by
  simp only [takePoly] at h
  split at h
  · obtain rfl := Option.some.inj h
    exact fun y hy => List.mem_of_mem_take (by simpa using hy)
  · contradiction

theorem rejNTTPoly_bound (seed : Bytes) (v : Poly) (h : rejNTTPoly seed = some v) :
    ∀ y ∈ v.toList, y < q := by
  intro y hy
  have hm := takePoly_entries _ _ h y hy
  obtain ⟨⟨lo,mid,hi⟩,_,hc⟩ := List.mem_filterMap.1 hm
  change coeffFromThreeBytes lo mid hi = some y at hc
  simp only [coeffFromThreeBytes] at hc
  split at hc
  · obtain rfl := Option.some.inj hc
    assumption
  · contradiction

theorem rejBoundedPoly_bound (eta : Nat) (seed : Bytes) (v : Poly) (h : rejBoundedPoly eta seed = some v) :
    ∀ y ∈ v.toList, y < q ∧ -(eta : Int) ≤ centeredMod q y ∧ centeredMod q y ≤ (eta : Int) := by
  intro y hy
  have hm := takePoly_entries _ _ h y hy
  obtain ⟨half,_,hc⟩ := List.mem_filterMap.1 hm
  unfold coeffFromHalfByte at hc
  split at hc
  · rename_i hh
    obtain rfl := Option.some.inj hc
    rw [centered_modQ _ (by simp [q]; omega) (by simp [q]; omega)]
    exact ⟨modQ_lt _, by omega, by omega⟩
  · split at hc
    · rename_i hh
      obtain rfl := Option.some.inj hc
      rw [centered_modQ _ (by simp [q]; omega) (by simp [q]; omega)]
      exact ⟨modQ_lt _, by omega, by omega⟩
    · contradiction

private theorem mapM_entries {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    have he : ys = [] := (Option.some.inj h).symm
    simp [he]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases hxs : xs.mapM f <;> simp [hx,hxs] at h
    obtain rfl := h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨w,hw,hw'⟩ := ih _ hxs _ hy
      exact ⟨w, by simp [hw], hw'⟩

private theorem expandA_rows (p : Params) (rho : Bytes) (a : Matrix) (h : expandA p rho = some a) :
    ∀ row ∈ a.toList, ∀ poly ∈ row.toList, ∀ y ∈ poly.toList, y < q := by
  unfold expandA at h
  let f := fun row => do
    let cols ← (List.range p.l).mapM (fun col => rejNTTPoly (rho ++ [col,row]))
    pure cols.toArray
  change ((List.range p.k).mapM f |>.bind fun rows => some rows.toArray) = some a at h
  cases hr : (List.range p.k).mapM f with
  | none => simp [hr] at h
  | some rows =>
    simp [hr] at h
    subst a
    intro row hrow poly hp
    obtain ⟨i,_,hi⟩ := mapM_entries f _ _ hr row (by simpa using hrow)
    dsimp [f] at hi
    cases hc : (List.range p.l).mapM (fun col => rejNTTPoly (rho ++ [col,i])) with
    | none => simp [hc] at hi
    | some cols =>
      simp [hc] at hi
      subst row
      obtain ⟨j,_,hj⟩ := mapM_entries _ _ _ hc poly (by simpa using hp)
      exact rejNTTPoly_bound _ _ hj

private theorem expandS_rows (p : Params) (rho : Bytes) (a b : Vector)
    (h : expandS p rho = some (a,b)) :
    (∀ poly ∈ a.toList, ∀ y ∈ poly.toList, y < q ∧
       -(p.eta : Int) ≤ centeredMod q y ∧ centeredMod q y ≤ (p.eta : Int)) ∧
    (∀ poly ∈ b.toList, ∀ y ∈ poly.toList, y < q ∧
       -(p.eta : Int) ≤ centeredMod q y ∧ centeredMod q y ≤ (p.eta : Int)) := by
  unfold expandS at h
  let f := fun i => rejBoundedPoly p.eta (rho ++ intToBytes 2 i)
  change (do
    let s1 ← (List.range p.l).mapM f
    let s2 ← (List.range' p.l p.k).mapM f
    some (s1.toArray,s2.toArray) : Option _) = some (a,b) at h
  cases h1 : (List.range p.l).mapM f <;> cases h2 : (List.range' p.l p.k).mapM f <;>
    simp [h1,h2] at h
  obtain ⟨rfl,rfl⟩ := h
  constructor <;> intro poly hp
  · obtain ⟨i,_,hi⟩ := mapM_entries f _ _ h1 poly (by simpa using hp)
    exact rejBoundedPoly_bound _ _ _ hi
  · obtain ⟨i,_,hi⟩ := mapM_entries f _ _ h2 poly (by simpa using hp)
    exact rejBoundedPoly_bound _ _ _ hi

private theorem ball_set (a : Poly) (i v : Nat) (ha : ∀ x ∈ a, x < q) (hv : v < q) :
    ∀ x ∈ a.set! i v, x < q := by
  intro x hx
  rcases _root_.Array.mem_or_eq_of_mem_setIfInBounds
    (show x ∈ a.setIfInBounds i v from hx) with h | rfl
  · exact ha _ h
  · exact hv

private theorem ball_entries (tau : Nat) (bytes : Bytes) (fuel t : Nat) (stream : Bytes) (c a : Poly)
    (hc : ∀ x ∈ c, x < q) (h : sampleBallLoop tau bytes fuel t stream c = some a) :
    ∀ x ∈ a, x < q := by
  induction fuel generalizing t stream c with
  | zero =>
    have he : c = a := Option.some.inj h
    simpa [← he] using hc
  | succ fuel ih =>
    simp only [sampleBallLoop] at h
    cases hNext : nextBallIndex (n-tau+t) stream with
    | none => simp [hNext] at h
    | some index =>
      obtain ⟨j,rest⟩ := index
      have hRead : c[j]! < q := by
        by_cases hj : j < c.size
        · rw [getElem!_pos c j hj]
          exact hc _ (_root_.Array.getElem_mem hj)
        · rw [getElem!_neg c j hj]
          decide
      have hs : ballSign bytes t < q := by unfold ballSign; split <;> decide
      have he := ball_set (c.set! (n-tau+t) c[j]!) j (ballSign bytes t)
        (ball_set c (n-tau+t) c[j]! hc hRead) hs
      apply ih (t+1) rest _ he
      simpa [hNext] using h

theorem sampleInBall_bound (p : Params) (seed : Bytes) (c : Poly) (h : sampleInBall p seed = some c) :
    ∀ x ∈ c, x < q := by
  unfold sampleInBall at h
  exact ball_entries _ _ _ _ _ _ _ (by simp [zeroPoly,q]) h

end Fips204

namespace qum.mldsa

open arith (Coefficients Canonical toPoly)
open qum.mldsa.sampling (takeMapped matrixPrefix)

theorem get_takeMapped {α β : Type} [Inhabited α] [Inhabited β] {n : Usize}
    (f : α → β) (a : Array α n) (count i : Nat) (hi : i < count) (hn : count ≤ n.val) :
    (takeMapped f a count)[i]! = f a.val[i]! := by
  have h : i < a.val.length := by simp; omega
  unfold takeMapped
  rw [getElem!_pos _ i (by simp [Nat.min_eq_left hn,hi]), List.getElem_map,
    List.getElem_take, getElem!_pos _ i h]

theorem mem_takeMapped {α β : Type} [Inhabited α] [Inhabited β] {n : Usize}
    (f : α → β) (a : Array α n) (count i : Nat) (hi : i < count) (hn : count ≤ n.val) :
    f a.val[i]! ∈ takeMapped f a count := by
  have h : i < (takeMapped f a count).length := by simp [takeMapped, Nat.min_eq_left hn, hi]
  rw [← get_takeMapped f a count i hi hn, getElem!_pos (takeMapped f a count) i h]
  exact List.getElem_mem h

theorem vector_from_range (v : Array Coefficients 8#usize) (rows offset : Nat) (f : Nat → Fips204.Poly)
    (hr : rows ≤ 8) (h : ∀ j < rows, toPoly v.val[j]! = f (offset+j)) :
    (takeMapped toPoly v rows).toArray = (List.range' offset rows).toArray.map f := by
  apply _root_.Array.ext
  · simp [takeMapped,Nat.min_eq_left hr]
  · intro j hj hj2
    have hJ : j < rows := by simpa [takeMapped,Nat.min_eq_left hr] using hj
    rw [List.getElem_toArray, ← getElem!_pos (takeMapped toPoly v rows) j (by simpa using hj),
      get_takeMapped toPoly v _ _ hJ hr, h _ hJ, _root_.Array.getElem_map,List.getElem_toArray,
      List.getElem_range']
    simp

theorem coeff_mem (a : Coefficients) (x : U32) (h : x ∈ a.val) :
    x.val ∈ (toPoly a).toList := by
  unfold toPoly
  exact List.mem_map_of_mem h

theorem canonical_of_poly (a : Coefficients) (h : ∀ x ∈ toPoly a, x < Fips204.q) :
    Canonical a := by
  intro x hx
  exact h _ (by simpa using coeff_mem a x hx)

theorem sampled_matrix_canonical (p : Fips204.Params) (rho : List Nat)
    (a : Array (Array Coefficients 7#usize) 8#usize) (hk : p.k ≤ 8) (hl : p.l ≤ 7)
    (h : Fips204.expandA p rho = some (matrixPrefix a p.l p.k).toArray) :
    ∀ i < p.k, ∀ j < p.l, Canonical a.val[i]!.val[j]! := by
  intro i hi j hj x hx
  have hrow : (takeMapped toPoly a.val[i]! p.l).toArray ∈ matrixPrefix a p.l p.k :=
    mem_takeMapped _ _ _ _ hi hk
  have hpoly : toPoly a.val[i]!.val[j]! ∈ takeMapped toPoly a.val[i]! p.l :=
    mem_takeMapped _ _ _ _ hj hl
  exact Fips204.expandA_rows _ _ _ h _ (by simpa using hrow) _ (by simpa using hpoly) _ (coeff_mem _ _ hx)

theorem sampled_secret_bounds (p : Fips204.Params) (rho : List Nat) (a b : Array Coefficients 8#usize)
    (hk : p.k ≤ 8) (hl : p.l ≤ 8)
    (h : Fips204.expandS p rho = some ((takeMapped toPoly a p.l).toArray, (takeMapped toPoly b p.k).toArray)) :
    (∀ i < p.l, ∀ x ∈ a.val[i]!.val, x.val < Fips204.q ∧
      -(p.eta : Int) ≤ Fips204.centeredMod Fips204.q x.val ∧
        Fips204.centeredMod Fips204.q x.val ≤ (p.eta : Int)) ∧
    (∀ i < p.k, ∀ x ∈ b.val[i]!.val, x.val < Fips204.q ∧
      -(p.eta : Int) ≤ Fips204.centeredMod Fips204.q x.val ∧
        Fips204.centeredMod Fips204.q x.val ≤ (p.eta : Int)) := by
  obtain ⟨ha,hb⟩ := Fips204.expandS_rows _ _ _ _ h
  constructor <;> intro i hi x hx
  · exact ha _ (by simpa using mem_takeMapped toPoly a p.l i hi hl) _ (coeff_mem _ _ hx)
  · exact hb _ (by simpa using mem_takeMapped toPoly b p.k i hi hk) _ (coeff_mem _ _ hx)

end qum.mldsa
