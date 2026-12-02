import QumProofs.MldsaHintCodec
import QumProofs.MldsaVerifyMath

open Aeneas Aeneas.Std Result

namespace qum.mldsa.codec

open qum.mldsa.sampling (takeMapped)

private abbrev Hints := Array (Array U8 256#usize) 8#usize

private def indicesFrom (r : Fips204.Poly) (j : Nat) : List Nat :=
  (List.range' j (256-j)).filter (fun k => r[k]! == 1)

private def packedRows : List Fips204.Poly → Nat → List Nat × List Nat
  | [], _ => ([],[])
  | r::rs, count =>
    let here := indicesFrom r 0
    let next := count+here.length
    let (later,ends) := packedRows rs next
    (here ++ later,next::ends)

private def scanRow (r : Fips204.Poly) (idx : _root_.Array Nat) : Id (_root_.Array Nat) :=
  forIn [:Fips204.n] idx (fun j a =>
    if r[j]! == 1 then pure (.yield (a.push j)) else pure (.yield a))

private theorem scanRow_list (r : Fips204.Poly) (idx : _root_.Array Nat) :
    (scanRow r idx).toList = idx.toList ++ indicesFrom r 0 := by
  have hfold (xs : List Nat) (a : _root_.Array Nat) :
      (xs.foldl (fun acc j => if r[j]! == 1 then acc.push j else acc) a).toList =
        a.toList ++ xs.filter (fun j => r[j]! == 1) := by
    induction xs generalizing a with
    | nil => simp
    | cons j tail ih =>
      simp only [List.foldl_cons]
      rw [ih,List.filter_cons]
      split <;> simp [List.append_assoc, *]
  have hstep (j : Nat) (a : _root_.Array Nat) :
      (if r[j]! == 1 then pure (.yield (a.push j)) else pure (.yield a) : Id (ForInStep _)) =
        pure (.yield (if r[j]! == 1 then a.push j else a)) := by split <;> simp [*]
  unfold scanRow
  simp only [hstep,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  exact hfold (List.range' 0 256) idx

private theorem pack_spec (p : Fips204.Params) (h : Fips204.Vector) :
    Fips204.hintBitPack p h =
      let (indices,ends) := packedRows h.toList 0
      indices ++ List.replicate (p.omega-indices.length) 0 ++ ends := by
  let body := fun (acc : _root_.Array Nat × _root_.Array Nat) (row : Fips204.Poly) =>
    let indices := (scanRow row acc.1).run
    (indices, acc.2.push indices.size)
  have hloop (rs : List Fips204.Poly) (acc : _root_.Array Nat × _root_.Array Nat) :
      let result := rs.foldl body acc
      let spec := packedRows rs acc.1.size
      result.1.toList = acc.1.toList ++ spec.1 ∧ result.2.toList = acc.2.toList ++ spec.2 := by
    induction rs generalizing acc with
    | nil => simp [packedRows]
    | cons r rs ih =>
      simp only [List.foldl_cons,packedRows]
      have h := ih (body acc r)
      have he : (body acc r).1.toList = acc.1.toList ++ indicesFrom r 0 := scanRow_list _ _
      have hl : (body acc r).1.size = acc.1.size + (indicesFrom r 0).length := by
        simpa using congrArg List.length he
      have hEnds : (body acc r).2.toList = acc.2.toList ++ [(body acc r).1.size] := by
        simp [body]
      simpa [he,hl,hEnds,List.append_assoc] using h
  unfold Fips204.hintBitPack
  have hBody : (fun row acc => do
      let indices ← scanRow row acc.1
      pure (.yield (indices,acc.2.push indices.size)) : Fips204.Poly →
        (_root_.Array Nat × _root_.Array Nat) → Id (ForInStep _)) = fun row acc => pure (.yield (body acc row)) := by
    rfl
  change (do
    let out ← forIn h (#[],#[]) (fun row acc => do
      let indices ← scanRow row acc.1
      pure (.yield (indices,acc.2.push indices.size)))
    pure (out.1.toList ++ List.replicate (p.omega-out.1.size) 0 ++ out.2.toList) : Id (List Nat)).run = _
  rw [← _root_.Array.forIn_toList,hBody,List.forIn_pure_yield_eq_foldl]
  have ho := hloop h.toList (#[],#[])
  have hIdx : (h.toList.foldl body (#[],#[])).1.toList = (packedRows h.toList 0).1 := by simpa using ho.1
  have hCount : (h.toList.foldl body (#[],#[])).1.size = (packedRows h.toList 0).1.length := by
    simpa using congrArg List.length hIdx
  have hEnd : (h.toList.foldl body (#[],#[])).2.toList = (packedRows h.toList 0).2 := by simpa using ho.2
  change (h.toList.foldl body (#[],#[])).1.toList ++
    List.replicate (p.omega-(h.toList.foldl body (#[],#[])).1.size) 0 ++
      (h.toList.foldl body (#[],#[])).2.toList = _
  rw [hIdx,hCount,hEnd]

private theorem slice_written (out : Slice U8) (i : Usize) (v : U8) :
    bvals (out.set i v) = (bvals out).set i.val v.val := by simp [bvals,Slice.set_val_eq,List.map_set]

private theorem fields_row (h : Hints) (out : Slice U8) (count row j : Usize)
    (hr : row.val < 8) (hi : j.val ≤ 256)
    (hFit : count.val+(indicesFrom (hintPoly h.val[row.val]!) j.val).length ≤ out.length)
    (hBit : ∀ x ∈ h.val[row.val]!.val, x.val ≤ 1) :
    hint_bit_pack_loop0_loop0 h out count row j ⦃ dst stop =>
      dst.length = out.length ∧ stop.val = count.val+(indicesFrom (hintPoly h.val[row.val]!) j.val).length ∧
        bvals dst = (bvals out).setSlice! count.val (indicesFrom (hintPoly h.val[row.val]!) j.val) ⦄ := by
  unfold hint_bit_pack_loop0_loop0
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hj : j.val < 256 := by scalar_tac
    step as ⟨r,hr'⟩
    have hR : r = h.val[row.val]! := by rw [getElem!_pos h.val row.val (by simpa using hr), hr']
    step as ⟨bit,hbit⟩
    have hb : bit.val = (hintPoly h.val[row.val]!)[j.val]! := by
      rw [← hR,hbit,hintPoly,getElem!_pos (abytes r).toArray j.val (by simpa [abytes_length] using hj),
        List.getElem_toArray]
      exact (List.getElem_map (fun x : U8 => x.val)).symm
    have hB : bit.val ≤ 1 := by rw [hbit]; exact hBit _ (by rw [← hR]; exact List.getElem_mem _)
    have hCons : indicesFrom (hintPoly h.val[row.val]!) j.val =
        (if bit.val = 1 then [j.val] else []) ++ indicesFrom (hintPoly h.val[row.val]!) (j.val+1) := by
      unfold indicesFrom
      rw [show 256-j.val = (256-(j.val+1))+1 by omega,List.range'_succ,List.filter_cons,← hb]
      by_cases he : bit.val = 1 <;> simp [he]
    have hChoose : (if bit != 0#u8 then do
        let v ← lift (UScalar.cast .U8 j)
        let dst ← Slice.update out count v
        let n ← count+1#usize
        ok (dst,n)
      else ok (out,count)) ⦃ next n => next.length = out.length ∧
        n.val = count.val + (if bit.val = 1 then 1 else 0) ∧
        bvals next = (bvals out).setSlice! count.val (if bit.val = 1 then [j.val] else []) ⦄ := by
      split
      · rename_i he
        have h1 : bit.val = 1 := by scalar_tac
        have hBound := hFit
        rw [hCons] at hBound
        simp only [h1,↓reduceIte,List.length_append,List.length_singleton] at hBound
        have hRoom : count.val < out.length := by omega
        have hRoom' : count.val < out.val.length := hRoom
        step as ⟨v,hV⟩
        have hVal : v.val = j.val := by rw [hV]; scalar_tac
        step as ⟨dst,hd⟩
        step as ⟨n,hn⟩
        refine ⟨by rw [Slice.length,hd,Slice.set_val_eq,List.length_set],by simp [hn,h1],?_⟩
        rw [hd,slice_written,hVal]
        simp only [h1,↓reduceIte]
        rw [setSlice_cons _ _ _ _ (by simp [bvals_length]; omega),setSlice_nil]
      · rename_i he
        have h0 : bit.val ≠ 1 := by scalar_tac
        simp [h0,setSlice_nil]
    step with hChoose as ⟨mid,n,hL,hN,hBytes⟩
    step as ⟨next,hNext⟩
    have hFit' : n.val+(indicesFrom (hintPoly h.val[row.val]!) next.val).length ≤ mid.length := by
      rw [hL,hN,hNext]
      rw [hCons,List.length_append] at hFit
      by_cases hX : bit.val = 1 <;> simp [hX] at hFit ⊢ <;> omega
    step with fields_row h mid n row next hr (by omega) hFit' hBit as ⟨dst,stop,hLen,hStop,hOut⟩
    refine ⟨hLen.trans hL,?_,?_⟩
    · rw [hStop,hN,hNext,hCons,List.length_append]
      by_cases hX : bit.val = 1 <;> simp [hX,Nat.add_assoc]
    · rw [hOut,hBytes,hN,hNext,hCons]
      by_cases hX : bit.val = 1
      · simp only [hX,↓reduceIte,List.singleton_append]
        have hRoom : count.val+1+(indicesFrom (hintPoly h.val[row.val]!) (j.val+1)).length ≤ (bvals out).length := by
          rw [bvals_length]
          rw [hCons] at hFit
          simpa only [hX,↓reduceIte,List.length_append,List.length_singleton,Nat.add_assoc] using hFit
        rw [setSlice_cons _ _ _ _ hRoom,setSlice_cons _ _ _ _ (by simpa using Nat.le_trans (Nat.le_add_right _ _) hRoom),setSlice_nil]
      · simp [hX,setSlice_nil]
  · rename_i hEnd
    simp only [arith.N] at hEnd
    have he : 256-j.val = 0 := by scalar_tac
    simp [indicesFrom,he,setSlice_nil]
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

private theorem merge_slices (buf a b : List Nat) (i : Nat)
    (h : i+a.length+b.length ≤ buf.length) :
    (buf.setSlice! i a).setSlice! (i+a.length) b = buf.setSlice! i (a++b) := by
  have h₁ : i+a.length ≤ buf.length := by omega
  have h₂ : i+a.length+b.length ≤ (buf.setSlice! i a).length := by simpa using h
  rw [setSlice_eq _ _ _ h₂,setSlice_eq buf a i h₁,setSlice_eq buf (a++b) i (by simp; omega)]
  have ht : ((buf.take i ++ a) ++ buf.drop (i+a.length)).take (i+a.length) = buf.take i ++ a :=
    List.take_left' (by simp [Nat.min_eq_left (by omega : i ≤ buf.length)])
  have hd : ((buf.take i ++ a) ++ buf.drop (i+a.length)).drop (i+a.length+b.length) = buf.drop (i+a.length+b.length) := by
    rw [show i+a.length+b.length = (buf.take i ++ a).length+b.length by
      simp [Nat.min_eq_left (by omega : i ≤ buf.length)],List.drop_append,
      List.drop_eq_nil_of_le (by omega),List.nil_append,List.drop_drop]
    simp [Nat.min_eq_left (by omega : i ≤ buf.length),Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [ht,hd]
  simp [List.length_append,List.append_assoc,Nat.add_assoc]

private theorem commute_slices (buf a b : List Nat) (i j : Nat)
    (hab : i+a.length ≤ j) (hb : j+b.length ≤ buf.length) :
    (buf.setSlice! i a).setSlice! j b = (buf.setSlice! j b).setSlice! i a := by
  apply List.ext_getElem?
  intro k
  by_cases hi : i ≤ k ∧ k < i+a.length
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega : k < j),
      List.setSlice!_getElem?_middle buf a i k (by omega),
      List.setSlice!_getElem?_middle (buf.setSlice! j b) a i k (by simp; omega)]
  · by_cases hj : j ≤ k ∧ k < j+b.length
    · rw [List.setSlice!_getElem?_suffix (buf.setSlice! j b) a i k (by omega),
        List.setSlice!_getElem?_middle (buf.setSlice! i a) b j k (by simp; omega),
        List.setSlice!_getElem?_middle buf b j k (by omega)]
    · have hA : k < i ∨ i+a.length ≤ k := by omega
      have hB : k < j ∨ j+b.length ≤ k := by omega
      rw [List.setSlice!_getElem?_same _ _ _ _ hA,List.setSlice!_getElem?_same _ _ _ _ hB,
          List.setSlice!_getElem?_same _ _ _ _ hA,List.setSlice!_getElem?_same _ _ _ _ hB]

private theorem packed_ends_length (rs : List Fips204.Poly) (n : Nat) :
    (packedRows rs n).2.length = rs.length := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih => simp [packedRows,ih]

private theorem row_weight (r : Fips204.Poly) (hr : r.size = 256)
    (hb : ∀ j < 256, r[j]! ≤ 1) : (indicesFrom r 0).length = r.toList.sum := by
  have hf (xs : List Nat) (h : ∀ j ∈ xs, j < 256) :
      (xs.filter (fun j => r[j]! == 1)).length = (xs.map (fun j => r[j]!)).sum := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      have hj := hb j (h j List.mem_cons_self)
      have ht : ∀ k ∈ js, k < 256 := fun k hk => h k (List.mem_cons_of_mem _ hk)
      simp only [List.filter_cons,List.map_cons,List.sum_cons,← ih ht]
      by_cases he : r[j]! = 1
      · simp [he,Nat.add_comm]
      · have he' : r[j]! = 0 := by omega
        simp [he']
  have he : (List.range' 0 256).map (fun j => r[j]!) = r.toList := by
    apply List.ext_getElem (by simp [hr])
    intro j hj hJ
    rw [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,
      getElem!_pos r _ (by simpa using hJ)]
    rfl
  rw [indicesFrom,hf,he]
  intro j hj
  rw [← List.range_eq_range',List.mem_range] at hj
  exact hj

theorem weight_list (rs : List Fips204.Poly) (n : Nat) :
    rs.foldl (fun acc row => row.foldl (· + ·) acc) n =
      n+(rs.map (fun row => row.toList.sum)).sum := by
  have row_sum (xs : List Nat) (acc : Nat) :
      xs.foldl (· + ·) acc = acc+xs.sum := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  induction rs generalizing n with
  | nil => simp
  | cons r rs ih =>
    have he (m : Nat) : r.foldl (· + ·) m = m + r.toList.sum := by
      rw [← _root_.Array.foldl_toList,row_sum]
    simp only [List.foldl_cons,he,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem packed_indices_length (rs : List Fips204.Poly) (n : Nat)
    (h : ∀ r ∈ rs, r.size = 256 ∧ ∀ j < 256, r[j]! ≤ 1) :
    (packedRows rs n).1.length = (rs.map (fun row => row.toList.sum)).sum := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hs,hb⟩ := h r List.mem_cons_self
    have ht : ∀ x ∈ rs, _ := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [packedRows,row_weight r hs hb,ih _ ht]

theorem hint_indices_weight (h : Hints) (k : Nat) (hk : k ≤ 8)
    (hb : ∀ i < k, ∀ x ∈ h.val[i]!.val, x.val ≤ 1) :
    (packedRows (hintsAt h k).toList 0).1.length =
      (hintsAt h k).foldl (fun n row => row.foldl (· + ·) n) 0 := by
  rw [← _root_.Array.foldl_toList,weight_list,Nat.zero_add]
  apply packed_indices_length
  intro row hRow
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hRow
  have hLen : (hintsAt h k).size = k := vector_size hintPoly h k hk
  have hK : i < k := by
    simpa only [_root_.Array.length_toList,hLen] using hi
  have hR : row = hintPoly h.val[i]! := by
    have hValid : i < (hintsAt h k).size := by simpa using hi
    rw [← he,_root_.Array.getElem_toList,← getElem!_pos (hintsAt h k) i hValid]
    exact vector_get hintPoly h k i hK hk
  rw [hR]
  refine ⟨by simp [hintPoly,abytes_length],?_⟩
  intro j hj
  have hJ : j < (abytes h.val[i]!).length := by simpa [abytes_length] using hj
  rw [hintPoly,getElem!_pos _ _ (by simpa using hJ),List.getElem_toArray]
  simp only [abytes,List.getElem_map]
  exact hb i hK _ (List.getElem_mem _)

private theorem hints_row (h : Hints) (k i : Nat) (hi : i < k) (hk : k ≤ 8) :
    (hintsAt h k).toList.drop i =
      hintPoly h.val[i]! :: (hintsAt h k).toList.drop (i+1) := by
  have ha : i < h.val.length := by simp; omega
  have ht : i < (h.val.take k).length := by simp; omega
  simp only [hintsAt,takeMapped,List.toList_toArray,← List.map_drop]
  conv_lhs => rw [List.drop_eq_getElem_cons ht]
  simp [getElem!_pos h.val i ha]

private theorem fields_rows (p : Params) (h : Hints) (out : Slice U8) (count row : Usize)
    (hk : p.k.val ≤ 8) (hr : row.val ≤ p.k.val) (hO : p.omega.val < 256)
    (hSize : out.length = p.omega.val+p.k.val)
    (hBit : ∀ i < p.k.val, ∀ x ∈ h.val[i]!.val, x.val ≤ 1)
    (hFit : count.val+((packedRows ((hintsAt h p.k.val).toList.drop row.val) count.val).1).length ≤ p.omega.val) :
    hint_bit_pack_loop0 p h out count row ⦃ omega dst stop =>
      let packed := packedRows ((hintsAt h p.k.val).toList.drop row.val) count.val
      omega = p.omega ∧ dst.length = out.length ∧ stop.val = count.val+packed.1.length ∧
        bvals dst = ((bvals out).setSlice! count.val packed.1).setSlice! (p.omega.val+row.val) packed.2 ⦄ := by
  unfold hint_bit_pack_loop0
  split
  · rename_i hit
    have hRow : row.val < p.k.val := hit
    let here := indicesFrom (hintPoly h.val[row.val]!) 0
    let rest := (hintsAt h p.k.val).toList.drop (row.val+1)
    have he : packedRows ((hintsAt h p.k.val).toList.drop row.val) count.val =
        (here ++ (packedRows rest (count.val+here.length)).1,
          (count.val+here.length) :: (packedRows rest (count.val+here.length)).2) := by
      rw [hints_row h _ _ hRow hk]
      rfl
    rw [he] at hFit
    simp only [List.length_append,Prod.fst] at hFit
    step with fields_row h out count row 0#usize (by omega) (by decide)
      (by change count.val+here.length ≤ out.length; omega) (hBit _ hRow)
      as ⟨mid,n,hMid,hN,hBytes⟩
    change n.val = count.val+here.length at hN
    change bvals mid = (bvals out).setSlice! count.val here at hBytes
    step as ⟨i,hI⟩
    step as ⟨byte,hByte⟩
    have hB : byte.val = n.val := by rw [hByte]; scalar_tac
    have hIn : i.val < mid.val.length := by change i.val < mid.length; omega
    step as ⟨m,hm⟩
    have hmL : m.length = out.length := by rw [Slice.length,hm,Slice.set_val_eq,List.length_set]; exact hMid
    have hmB : bvals m = (bvals mid).setSlice! i.val [n.val] := by
      rw [hm,slice_written,hB,setSlice_cons _ _ _ _ (by simp [bvals_length]; omega),setSlice_nil]
    step as ⟨next,hNext⟩
    have hDec := usize_successor_decreases _ _ hNext
    step with fields_rows p h m n next hk (by omega) hO (hmL.trans hSize) hBit
      (by rw [hNext,hN]; exact (by simpa only [Nat.add_assoc] using hFit)) as ⟨om,dst,stop,hOm,hLen,hStop,hOut⟩
    simp only [he,Prod.fst,Prod.snd]
    refine ⟨hOm,hLen.trans hmL,?_,?_⟩
    · rw [hStop,hNext,hN,List.length_append]
      exact Nat.add_assoc _ _ _
    · rw [hOut,hmB,hBytes,hNext,hI]
      let packed := packedRows rest n.val
      change ((((bvals out).setSlice! count.val here).setSlice! (p.omega.val+row.val) [n.val]).setSlice!
        n.val packed.1).setSlice! (p.omega.val+(row.val+1)) packed.2 = _
      have hNfit : n.val+packed.1.length ≤ p.omega.val := by rw [show packed = packedRows rest n.val by rfl,hN]; omega
      have hEnds : packed.2.length = p.k.val-(row.val+1) := by
        simp only [packed,packed_ends_length,rest,hintsAt,takeMapped,List.toList_toArray,
          List.length_drop,List.length_map,List.length_take,Array.length_eq,Nat.min_eq_left hk]
        exact congrArg (·-(row.val+1)) (Nat.min_eq_left hk)
      have hJoin : count.val+here.length+packed.1.length ≤ (bvals out).length := by
        rw [bvals_length,hSize]
        omega
      have hPut : p.omega.val+row.val+1+packed.2.length ≤ ((bvals out).setSlice! count.val
          (here++packed.1)).length := by
        rw [List.length_setSlice!,bvals_length,hSize,hEnds]
        omega
      rw [← commute_slices _ packed.1 [n.val] n.val _
            (by omega) (by simp only [bvals_length,hSize,List.length_setSlice!,List.length_singleton]; omega)]
      have hFirst := merge_slices (bvals out) here packed.1 count.val hJoin
      rw [← hN] at hFirst
      rw [hFirst,show p.omega.val+(row.val+1) = p.omega.val+row.val+[n.val].length by simp [Nat.add_assoc],
        merge_slices _ [n.val] _ _ hPut]
      simp [packed,hN]
  · rename_i hStop
    have hEnd : row.val = p.k.val := by scalar_tac
    have he : (hintsAt h p.k.val).toList.drop row.val = [] := by
      apply List.drop_eq_nil_of_le
      simp [hintsAt,takeMapped,hEnd,Nat.min_eq_left hk]
    simp [he,packedRows,setSlice_nil]
termination_by Usize.max - row.val
decreasing_by (simp_wf; assumption)

private theorem pad_indices (stop : Usize) (out : Slice U8) (atIndex : Usize)
    (hFit : stop.val ≤ out.length) :
    hint_bit_pack_loop1 stop out atIndex ⦃ dst =>
      dst.length = out.length ∧
        bvals dst = (bvals out).setSlice! atIndex.val (List.replicate (stop.val-atIndex.val) 0) ⦄ := by
  unfold hint_bit_pack_loop1
  split
  · rename_i hit
    have hAt : atIndex.val < stop.val := hit
    have hLt : atIndex.val < out.val.length := by change atIndex.val < out.length; omega
    step as ⟨mid,hMid⟩
    have hL : mid.length = out.length := by rw [Slice.length,hMid,Slice.set_val_eq,List.length_set]
    step as ⟨next,hNext⟩
    have hDec := usize_successor_decreases _ _ hNext
    step with pad_indices stop mid next (by omega) as ⟨dst,hLen,hOut⟩
    refine ⟨hLen.trans hL,?_⟩
    have hs : atIndex.val+1+(List.replicate (stop.val-(atIndex.val+1)) 0).length ≤ (bvals out).length := by
      simp only [bvals_length,List.length_replicate]
      omega
    rw [hOut,hMid,slice_written,hNext,show stop.val-atIndex.val = (stop.val-(atIndex.val+1))+1 by omega,
      List.replicate_succ,setSlice_cons _ _ _ _ hs]
    rfl
  · rename_i hStop
    simp [show stop.val-atIndex.val = 0 by scalar_tac,setSlice_nil]
termination_by Usize.max - atIndex.val
decreasing_by (simp_wf; assumption)

/-- Algorithm 20 overwrites all index slots and row endpoints, regardless of
    the contents of the caller's buffer. -/
theorem hint_bit_pack_spec (p : Params) (ref : Fips204.Params) (hp : p.Matches ref)
    (h : Hints) (out : Slice U8) (hk : p.k.val ≤ 8) (hO : p.omega.val < 256)
    (hSize : out.length = p.omega.val+p.k.val)
    (hBit : ∀ i < p.k.val, ∀ x ∈ h.val[i]!.val, x.val ≤ 1)
    (hFit : ((packedRows (hintsAt h p.k.val).toList 0).1).length ≤ p.omega.val) :
    hint_bit_pack p h out ⦃ dst => dst.length = out.length ∧
      bvals dst = Fips204.hintBitPack ref (hintsAt h p.k.val) ⦄ := by
  unfold hint_bit_pack
  step with fields_rows p h out 0#usize 0#usize hk (Nat.zero_le _) hO hSize hBit
    (by simpa using hFit) as ⟨om,mid,n,hOm,hLen,hN,hMid⟩
  let packed := packedRows (hintsAt h p.k.val).toList 0
  simp only [Nat.zero_add,List.drop_zero] at hN hMid
  change n.val = packed.1.length at hN
  change bvals mid = ((bvals out).setSlice! 0 packed.1).setSlice! p.omega.val packed.2 at hMid
  have he : packed.2.length = p.k.val := by
    simp [packed,packed_ends_length,hintsAt,takeMapped,Nat.min_eq_left hk]
  step with pad_indices om mid n (by rw [hOm,hLen,hSize]; omega) as ⟨dst,hDst,hOut⟩
  refine ⟨hDst.trans hLen,?_⟩
  let pad := List.replicate (p.omega.val-packed.1.length) 0
  have hFull : packed.1.length + pad.length = p.omega.val := by
    change packed.1.length+List.length (List.replicate (p.omega.val-packed.1.length) 0) = _
    simp only [List.length_replicate]
    exact Nat.add_sub_of_le hFit
  rw [hOut,hMid,hOm,hN,← commute_slices _ pad packed.2 packed.1.length
    p.omega.val hFull.le (by simp [he,bvals_length,hSize])]
  have hFirst := merge_slices (bvals out) packed.1 pad 0 (by rw [Nat.zero_add,hFull,bvals_length,hSize]; omega)
  have hLast := merge_slices (bvals out) (packed.1++pad) packed.2 0 (by simp [hFull,he,bvals_length,hSize])
  simp only [Nat.zero_add,List.length_append,hFull] at hFirst hLast
  have hAllLen : (packed.1++pad++packed.2).length = (bvals out).length := by
    simp only [List.length_append,hFull,he,bvals_length,hSize]
  rw [hFirst,hLast,setSlice_eq _ _ _ (by simpa using hAllLen.le),pack_spec]
  have hOmega : p.omega.val = ref.omega := hp.2.2.2.2.2.2.1
  have hPad : pad = List.replicate (ref.omega-packed.1.length) 0 := by simp [pad,hOmega]
  change (bvals out).take 0 ++ (packed.1++pad++packed.2) ++
    (bvals out).drop (0+(packed.1++pad++packed.2).length) = packed.1 ++
      List.replicate (ref.omega-packed.1.length) 0 ++ packed.2
  rw [Nat.zero_add,hAllLen,List.drop_length,List.append_nil,List.take_zero,List.nil_append,hPad]

end qum.mldsa.codec
