import QumProofs.MldsaNtt

open Aeneas Aeneas.Std Result

namespace qum.mldsa.arith

private def productAt (a b : Coefficients) (j : Nat) : Nat :=
  Fips204.mul (toPoly a)[j]! (toPoly b)[j]!

private def addProductAt (a b r : Coefficients) (j : Nat) : Nat :=
  Fips204.add (toPoly r)[j]! (productAt a b j)

private theorem update_after (r out : Coefficients) (w : U32) (j : Usize)
    (f : Nat → Nat → Nat) (hj : j.val < 256)
    (hw : w.val = f j.val (toPoly r)[j.val]!)
    (h : ∀ k < 256, (toPoly out)[k]! =
        if k < j.val+1 then (toPoly (r.set j w))[k]!
        else f k (toPoly (r.set j w))[k]!) :
    ∀ k < 256, (toPoly out)[k]! =
      if k < j.val then (toPoly r)[k]! else f k (toPoly r)[k]! := by
  intro k hk
  rw [h k hk, poly_set]
  by_cases he : k = j.val
  · subst k
    rw [_root_.Array.getElem!_set!_self _ _ _ (by simpa)]
    simp [hw]
  · have hlt : k < j.val + 1 ↔ k < j.val := by omega
    simp only [_root_.Array.getElem!_set!_ne _ _ _ _ (Ne.symm he), hlt]

private theorem product_loop_spec (a b r : Coefficients) (j : Usize)
    (ha : Canonical a) (hb : Canonical b) (hr : Canonical r) :
    product_loop a b r j ⦃ out => Canonical out ∧ ∀ k < 256,
      (toPoly out)[k]! = if k < j.val then (toPoly r)[k]! else productAt a b k ⦄ := by
  unfold product_loop
  split
  · rename_i hlt
    simp only [N] at hlt
    have hj : j.val < 256 := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hxw : x.val < Fips204.q := by rw [hx]; apply canonical_get ha
    have hyw : y.val < Fips204.q := by rw [hy]; apply canonical_get hb
    step with mul_q_spec x y hxw hyw as ⟨z, hz, hzw⟩
    step as ⟨r1, hr1⟩
    step as ⟨j1, hj1⟩
    have hw : Canonical r1 := by rw [hr1]; exact canonical_set hr j z hzw
    step with product_loop_spec a b r1 j1 ha hb hw as ⟨out, hOut, hp⟩
    refine ⟨hOut, update_after r out z j (fun k _ => productAt a b k) hj ?_ ?_⟩
    · rw [hz, productAt, poly_get, poly_get, hx, hy] <;> simpa
    · simpa only [hj1, hr1] using hp
  · rename_i hge
    simp only [N] at hge
    simp only [WP.spec_ok]
    exact ⟨hr, fun k hk => by simp [show k < j.val by scalar_tac]⟩
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

private theorem add_product_loop_spec (a b r : Coefficients) (j : Usize)
    (ha : Canonical a) (hb : Canonical b) (hr : Canonical r) :
    add_product_loop a b r j ⦃ out => Canonical out ∧ ∀ k < 256,
      (toPoly out)[k]! = if k < j.val then (toPoly r)[k]! else addProductAt a b r k ⦄ := by
  unfold add_product_loop
  split
  · rename_i hlt
    simp only [N] at hlt
    have hj : j.val < 256 := by scalar_tac
    step as ⟨w, hw⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hww : w.val < Fips204.q := by rw [hw]; apply canonical_get hr
    have hxw : x.val < Fips204.q := by rw [hx]; apply canonical_get ha
    have hyw : y.val < Fips204.q := by rw [hy]; apply canonical_get hb
    step with mul_q_spec x y hxw hyw as ⟨z, hz, hzw⟩
    step with add_q_spec w z hww hzw as ⟨value, hv, hvw⟩
    step as ⟨r1, hr1⟩
    step as ⟨j1, hj1⟩
    have hCanon : Canonical r1 := by rw [hr1]; exact canonical_set hr j value hvw
    step with add_product_loop_spec a b r1 j1 ha hb hCanon as ⟨out, hOut, hp⟩
    refine ⟨hOut, update_after r out value j
      (fun k acc => Fips204.add acc (productAt a b k)) hj ?_ ?_⟩
    · rw [hv, hz, productAt, poly_get, poly_get, poly_get, hw, hx, hy] <;> simpa
    · simpa only [hj1, hr1, addProductAt] using hp
  · rename_i hge
    simp only [N] at hge
    simp only [WP.spec_ok]
    exact ⟨hr, fun k hk => by simp [show k < j.val by scalar_tac]⟩
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

private theorem map₂_get (f : Nat → Nat → Nat) (a b : Fips204.Poly) (k : Nat) (hk : k < 256) :
    (Fips204.map₂ f a b)[k]! = f a[k]! b[k]! := by
  unfold Fips204.map₂
  rw [getElem!_pos _ k (by simpa [Fips204.n] using hk), _root_.Array.getElem_map,
    List.getElem_toArray, List.getElem_range]

@[step] theorem product_spec (a b r : Coefficients) (ha : Canonical a) (hb : Canonical b)
    (hr : Canonical r) :
    product a b r ⦃ out => Canonical out ∧ toPoly out = Fips204.product (toPoly a) (toPoly b) ⦄ := by
  unfold product
  step with product_loop_spec a b r 0#usize ha hb hr as ⟨out, hw, h⟩
  refine ⟨hw, ?_⟩
  apply _root_.Array.ext
  · simp [Fips204.product, Fips204.map₂, Fips204.n]
  · intro k h1 h2
    have hk : k < 256 := by simpa using h1
    have he := h k hk
    rw [← getElem!_pos (toPoly out) k h1, ← getElem!_pos _ k h2, Fips204.product,
      map₂_get _ _ _ k hk]
    simpa [productAt] using he

@[step] theorem add_product_spec (a b r : Coefficients) (ha : Canonical a) (hb : Canonical b)
    (hr : Canonical r) :
    add_product a b r ⦃ out => Canonical out ∧ toPoly out =
      Fips204.map₂ Fips204.add (toPoly r) (Fips204.product (toPoly a) (toPoly b)) ⦄ := by
  unfold add_product
  step with add_product_loop_spec a b r 0#usize ha hb hr as ⟨out, hw, h⟩
  refine ⟨hw, ?_⟩
  apply _root_.Array.ext
  · simp [Fips204.map₂, Fips204.n]
  · intro k h1 h2
    have hk : k < 256 := by simpa using h1
    have he := h k hk
    rw [← getElem!_pos (toPoly out) k h1, ← getElem!_pos _ k h2, map₂_get _ _ _ k hk,
      Fips204.product, map₂_get _ _ _ k hk]
    simpa [addProductAt, productAt] using he

end qum.mldsa.arith

namespace qum.mldsa

open arith (Coefficients Canonical toPoly add_product_spec)

private abbrev Row := Array Coefficients 7#usize
private abbrev Column := Array Coefficients 8#usize

def rowStep (a : Row) (v : Column) (acc : Fips204.Poly) (j : Nat) : Fips204.Poly :=
  Fips204.map₂ Fips204.add acc (Fips204.product (toPoly a.val[j]!) (toPoly v.val[j]!))

private theorem row_spec (a : Row) (v : Column) (cols : Usize) (out : Coefficients) (col : Usize)
    (hcols : cols.val ≤ 7) (hw : Canonical out)
    (ha : ∀ j < cols.val, Canonical a.val[j]!) (hv : ∀ j < cols.val, Canonical v.val[j]!) :
    matrix_product_row_loop a v cols out col ⦃ r => Canonical r ∧
      toPoly r = (List.range' col.val (cols.val-col.val)).foldl (rowStep a v) (toPoly out) ⦄ := by
  unfold matrix_product_row_loop
  split
  · rename_i hlt
    have hcol : col.val < cols.val := hlt
    have hla : col.val < a.val.length := by simp; omega
    have hlv : col.val < v.val.length := by simp; omega
    step as ⟨a1, ha1⟩
    step as ⟨v1, hv1⟩
    have hA : a1 = a.val[col.val]! := by simpa [getElem!_pos a.val col.val hla] using ha1
    have hV : v1 = v.val[col.val]! := by simpa [getElem!_pos v.val col.val hlv] using hv1
    step with add_product_spec a1 v1 out
      (by rw [hA]; exact ha _ hcol) (by rw [hV]; exact hv _ hcol) hw as ⟨out1, hW, hOut⟩
    step as ⟨col1, hc1⟩
    step with row_spec a v cols out1 col1 hcols hW ha hv as ⟨r, hr, he⟩
    refine ⟨hr, ?_⟩
    rw [he, hc1, hOut, hA, hV, show cols.val - col.val = (cols.val - (col.val+1))+1 by omega,
      List.range'_succ, List.foldl_cons, rowStep]
  · rename_i hstop
    have hzero : cols.val - col.val = 0 := by scalar_tac
    simp [hw, hzero]
termination_by Usize.max - col.val
decreasing_by scalar_decr_tac

/-- The row accumulator implements the dot product over T_q in §7.6. -/
theorem matrix_product_row_spec (a : Row) (v : Column) (cols : Usize) (out : Coefficients)
    (hcols : cols.val ≤ 7)
    (ha : ∀ j < cols.val, Canonical a.val[j]!) (hv : ∀ j < cols.val, Canonical v.val[j]!) :
    matrix_product_row a v cols out ⦃ r => Canonical r ∧
      toPoly r = (List.range cols.val).foldl (rowStep a v) Fips204.zeroPoly ⦄ := by
  unfold matrix_product_row
  let zero := Array.repeat 256#usize 0#u32
  have hz : Canonical zero := by
    intro x hx
    rw [show zero.val = List.replicate 256 0#u32 by simp [zero, Array.repeat_val]] at hx
    simp [List.eq_of_mem_replicate hx, Fips204.q]
  have hp : toPoly zero = Fips204.zeroPoly := by
    apply _root_.Array.toList_inj.1
    simp only [toPoly, zero, Fips204.zeroPoly, Fips204.n, Array.repeat_val,
      List.toList_toArray, List.map_replicate, _root_.Array.toList_replicate]
    rfl
  step with row_spec a v cols zero 0#usize hcols hz ha hv as ⟨r, hr, ho⟩
  change toPoly (Array.repeat 256#usize 0#u32) = Fips204.zeroPoly at hp
  exact ⟨hr, by simpa only [List.range_eq_range', hp,
    show (0#usize).val = 0 by rfl, Nat.sub_zero] using ho⟩

private theorem column_set (a : Column) (i : Usize) (value : Coefficients) (j : Nat) (hj : j < 8) :
    (a.set i value).val[j]! = if i.val = j then value else a.val[j]! := by
  rw [Array.set_val_eq, getElem!_pos _ j (by simpa using hj)]
  by_cases he : i.val = j
  · simp [he]
  · rw [List.getElem_set_ne he]
    simp [he, getElem!_pos a.val j (by simpa using hj)]

private theorem ntt_vector_loop_spec (v : Column) (rows i : Usize)
    (hrows : rows.val ≤ 8) (hw : ∀ j < rows.val, Canonical v.val[j]!) :
    ntt_vector_loop v rows i ⦃ out => ∀ j < rows.val,
      Canonical out.val[j]! ∧ toPoly out.val[j]! =
        if j < i.val then toPoly v.val[j]! else Fips204.ntt (toPoly v.val[j]!) ⦄ := by
  unfold ntt_vector_loop
  split
  · rename_i hlt
    have hi : i.val < rows.val := hlt
    have hit : i.val < v.val.length := by simp; omega
    step as ⟨a, put, ha, hp⟩
    have he : a = v.val[i.val]! := by simpa [getElem!_pos v.val i.val hit] using ha
    step with arith.ntt_spec a (he ▸ hw i.val hi) as ⟨b, hb, hb'⟩
    step as ⟨i1, hi1⟩
    have hr : ∀ j < rows.val, Canonical (put b).val[j]! := by
      intro j hj
      rw [hp, column_set v i b j (by omega)]
      split
      · exact hb
      · exact hw _ hj
    step with ntt_vector_loop_spec (put b) rows i1 hrows hr as ⟨out, ho⟩
    rename_i j hj
    obtain ⟨hcan, hval⟩ := ho j hj
    refine ⟨hcan, ?_⟩
    rw [hval, hi1, hp, column_set v i b j (by omega)]
    by_cases hs : i.val = j
    · simp [← hs, hb', he]
    · have hiff : j < i.val+1 ↔ j < i.val := by omega
      simp [hs, hiff]
  · rename_i hge
    simp only [WP.spec_ok]
    intro j hj
    exact ⟨hw _ hj, by simp [show j < i.val by scalar_tac]⟩
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

theorem ntt_vector_spec (v : Column) (rows : Usize)
    (hrows : rows.val ≤ 8) (hw : ∀ j < rows.val, Canonical v.val[j]!) :
    ntt_vector v rows ⦃ out => ∀ j < rows.val,
      Canonical out.val[j]! ∧ toPoly out.val[j]! = Fips204.ntt (toPoly v.val[j]!) ⦄ := by
  simpa using ntt_vector_loop_spec v rows 0#usize hrows hw

end qum.mldsa
