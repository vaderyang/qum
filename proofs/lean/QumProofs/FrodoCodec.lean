import QumProofs.FrodoSpec
import QumProofs.KeccakPrims
import QumProofs.MldsaHash

open Aeneas Aeneas.Std Result

namespace qum.frodokem

@[step] theorem join_le_spec (low high : U8) :
    join_le low high ⦃ r => r.val = FrodoSpec.wordLE low.val high.val ⦄ := by
  unfold join_le
  step*
  rw [UScalar.val_or, i2_post, i_post, i1_post, U8.cast_U16_val_eq,
    U8.cast_U16_val_eq, Nat.shiftLeft_eq]
  have hlo : low.val < 256 := low.hBounds
  have hhi : high.val < 256 := high.hBounds
  rw [show U16.size = 65536 by simp [U16.size, U16.numBits, UScalarTy.numBits],
    Nat.mod_eq_of_lt (show high.val * 2^8 < 65536 by omega),
    Nat.or_comm, Nat.mul_comm high.val, ← Nat.two_pow_add_eq_or_of_lt (i := 8) hlo]
  simp [FrodoSpec.wordLE, Nat.add_comm]

@[step] theorem read_word_spec (little : Bool) (bytes : Slice U8) (word : Usize)
    (h : 2 * word.val + 1 < bytes.length) :
    read_word little bytes word ⦃ r => r.val =
      FrodoSpec.wordAt little (bvals bytes).toArray word.val ⦄ := by
  unfold read_word
  step as ⟨idx, hIdx⟩
  step as ⟨first, hFirst⟩
  step as ⟨idx1, hIdx1⟩
  step as ⟨second, hSecond⟩
  have firstVal : (bvals bytes)[2 * word.val]! = first.val := by
    rw [← hIdx, bvals_get _ _ (by scalar_tac), hFirst]
  have secondVal : (bvals bytes)[2 * word.val + 1]! = second.val := by
    rw [← hIdx, ← hIdx1, bvals_get _ _ (by scalar_tac), hSecond]
  cases little <;> simp only [Bool.false_eq_true, ↓reduceIte, FrodoSpec.wordAt,
    List.getElem!_toArray, firstVal, secondVal] <;> exact join_le_spec _ _

@[step] theorem write_word_spec (little : Bool) (bytes : Slice U8) (word : Usize) (value : U16)
    (h : 2 * word.val + 1 < bytes.length) :
    write_word little bytes word value ⦃ r => r.length = bytes.length ∧
      bvals r = (bvals bytes).setSlice! (2*word.val) (FrodoSpec.wordBytes little value.val) ⦄ := by
  unfold write_word
  step as ⟨low, hLow⟩
  step as ⟨hi, hHi, _⟩
  step as ⟨high, hHigh⟩
  have lowVal : low.val = value.val % 256 := by
    simpa [UScalar.cast_val_eq, UScalarTy.numBits] using congrArg UScalar.val hLow
  have highVal : high.val = value.val / 256 := by
    rw [hHigh, UScalar.cast_val_eq, hHi, Nat.shiftRight_eq_div_pow]
    change value.val / 256 % (2^8) = value.val / 256
    exact Nat.mod_eq_of_lt (by have hv : value.val < 65536 := value.hBounds; omega)
  cases little <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;> step*
  all_goals
    refine ⟨by rw [r_post, bytes1_post]; simp, ?_⟩
    simp only [r_post, bytes1_post, bvals, Slice.set_val_eq, List.map_set, i2_post, i1_post,
      FrodoSpec.wordBytes, lowVal, highVal, Bool.false_eq_true, ↓reduceIte]
    rw [setSlice_cons _ _ _ _ (by simp [Slice.length] at h ⊢; omega),
      setSlice_cons _ _ _ _ (by simp [Slice.length] at h ⊢; omega), setSlice_nil]

private theorem unpack_row_loop_spec (little : Bool) {c : Usize} (bytes : Slice U8)
    (start : Usize) (row : Array U16 c) (j : Usize)
    (h : 2*(start.val + c.val) ≤ bytes.length) :
    unpack_row_loop little bytes start row j ⦃ out => ∀ k < c.val, out.val[k]!.val =
      if j.val ≤ k then FrodoSpec.wordAt little (bvals bytes).toArray (start.val + k)
      else row.val[k]!.val ⦄ := by
  unfold unpack_row_loop
  split
  · rename_i hlt
    step as ⟨idx, hIdx⟩
    step with read_word_spec little bytes idx (by scalar_tac) as ⟨word, hWord⟩
    step as ⟨updated, hUpdated⟩
    step as ⟨next, hNext⟩
    step with unpack_row_loop_spec little bytes start updated next h as ⟨out, hOut⟩
    rename_i k hk
    have hr : k < row.val.length := by simpa
    rw [hOut k hk, hNext, hUpdated, Array.set_val_eq,
      getElem!_pos (row.val.set j.val word) k (by simpa using hr)]
    by_cases eq : k = j.val
    · subst k
      rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem_set_self, hWord, hIdx]
    · rw [List.getElem_set_ne (Ne.symm eq), ← getElem!_pos row.val k hr]
      simp only [show j.val + 1 ≤ k ↔ j.val ≤ k by omega]
  · simp only [WP.spec_ok]
    intro k hk
    rw [ite_eq_right (by scalar_tac)]
termination_by c.val - j.val
decreasing_by scalar_decr_tac

/-- Row unpacking reads the exact canonical coefficients, including the
    little-endian two's-complement representation of the secret matrix. -/
theorem unpack_row_spec (little : Bool) {c : Usize} (bytes : Slice U8) (start : Usize)
    (row : Array U16 c) (h : 2*(start.val + c.val) ≤ bytes.length) :
    unpack_row little bytes start row ⦃ out => ∀ k < c.val,
      out.val[k]!.val = FrodoSpec.wordAt little (bvals bytes).toArray (start.val + k) ⦄ := by
  simpa using unpack_row_loop_spec little bytes start row 0#usize h

/-- The two 16-bit serializations are bijective on each pair of bytes. -/
theorem word_codec_roundtrips (little : Bool) (low high word : Nat)
    (hl : low < 256) :
    (FrodoSpec.wordAt little (FrodoSpec.wordBytes little word).toArray 0 = word) ∧
    FrodoSpec.wordBytes little (FrodoSpec.wordLE low high) =
      (if little then [low, high] else [high, low]) := by
  cases little <;> simp [FrodoSpec.wordAt, FrodoSpec.wordBytes, FrodoSpec.wordLE] <;> omega

/-- Writing a coefficient makes its two wire bytes decode uniquely, and
    leaves every other coefficient in the buffer intact. -/
theorem write_word_value_spec (little : Bool) (bytes : Slice U8) (index : Usize) (value : U16)
    (hlen : 2*index.val+1 < bytes.length) :
    write_word little bytes index value ⦃ out => out.length = bytes.length ∧
      ∀ k, 2*k+1 < bytes.length →
        FrodoSpec.wordAt little (bvals out).toArray k =
          if k = index.val then value.val else FrodoSpec.wordAt little (bvals bytes).toArray k ⦄ := by
  apply WP.spec_mono (write_word_spec little bytes index value hlen)
  intro out h
  refine ⟨h.1, ?_⟩
  intro k hk
  rw [h.2]
  have hl : 2*index.val+1 < (bvals bytes).length := by simpa [bvals_length]
  have h0 : 2*k < (bvals bytes).length := by rw [bvals_length]; omega
  have h1 : 2*k+1 < (bvals bytes).length := by simpa [bvals_length]
  unfold FrodoSpec.wordBytes at *
  cases little <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals
    rw [setSlice_cons _ _ _ _ (by simp; omega), setSlice_cons _ _ _ _ (by simp; omega), setSlice_nil]
    unfold FrodoSpec.wordAt
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem!_toArray]
    rw [getElem!_pos _ (2*k) (by simpa), getElem!_pos _ (2*k+1) (by simpa)]
    by_cases eq : k = index.val
    · subst k
      rw [ite_eq_left rfl, List.getElem_set_self, List.getElem_set_ne (by omega), List.getElem_set_self]
      unfold FrodoSpec.wordLE
      omega
    · rw [ite_eq_right eq]
      simp only [List.getElem_set_ne (show 2*index.val+1 ≠ 2*k by omega),
        List.getElem_set_ne (show 2*index.val+1 ≠ 2*k+1 by omega),
        List.getElem_set_ne (show 2*index.val ≠ 2*k by omega),
        List.getElem_set_ne (show 2*index.val ≠ 2*k+1 by omega),
        getElem!_pos (bvals bytes) (2*k) h0, getElem!_pos (bvals bytes) (2*k+1) h1]

def coefficient {r c : Usize} (a : Array (Array U16 c) r) (i j : Nat) : Nat :=
  a.val[i]!.val[j]!.val

theorem coefficient_set_row {r c : Usize} (m : Array (Array U16 c) r)
    (i : Usize) (row : Array U16 c) (a b : Nat) (ha : a < r.val) :
    coefficient (m.set i row) a b =
      if a = i.val then row.val[b]!.val else coefficient m a b := by
  have h : a < m.val.length := by simpa
  unfold coefficient
  rw [Array.set_val_eq, getElem!_pos _ a (by simpa using h)]
  by_cases he : a = i.val
  · subst a
    simp
  · rw [ite_eq_right he, List.getElem_set_ne (Ne.symm he), getElem!_pos m.val _ h]

theorem coefficient_set {r c : Usize} (m : Array (Array U16 c) r) (i j : Usize)
    (a b : Nat) (ha : a < r.val) (hb : b < c.val) (v : U16) :
    coefficient (m.set i (m.val[i.val]!.set j v)) a b =
      if a = i.val ∧ b = j.val then v.val else coefficient m a b := by
  rw [coefficient_set_row _ _ _ _ _ ha]
  by_cases he : a = i.val
  · subst a
    simp only [true_and, ite_true, Array.set_val_eq]
    rw [getElem!_pos _ b (by simpa using hb)]
    by_cases hf : b = j.val
    · subst b; simp
    · rw [List.getElem_set_ne (Ne.symm hf), ite_eq_right hf, coefficient,
        getElem!_pos _ b (by simpa using hb)]
  · simp [he]

abbrev matrixOf {r c : Usize} (m : Array (Array U16 c) r) : FrodoSpec.Matrix :=
  FrodoSpec.matrix r.val c.val (coefficient m)

theorem matrix_get {r c i j : Nat} (f : Nat → Nat → Nat) (hi : i < r) (hj : j < c) :
    ((FrodoSpec.matrix r c f)[i]!)[j]! = f i j := by
  unfold FrodoSpec.matrix
  rw [getElem!_pos _ i (by simpa using hi), _root_.Array.getElem_ofFn,
    getElem!_pos _ j (by simpa using hj), _root_.Array.getElem_ofFn]

theorem matrix_congr {r c : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i < r, ∀ j < c, f i j = g i j) :
    FrodoSpec.matrix r c f = FrodoSpec.matrix r c g := by
  unfold FrodoSpec.matrix
  congr 1
  funext i
  congr 1
  funext j
  exact h i.val i.isLt j.val j.isLt

theorem matrixOf_get {r c : Usize} (m : Array (Array U16 c) r) {i j : Nat}
    (hi : i < r.val) (hj : j < c.val) :
    ((matrixOf m)[i]!)[j]! = coefficient m i j := matrix_get _ hi hj

theorem unpack_get (little : Bool) (r c : Nat) (bytes : List Nat)
    (i j : Nat) (hi : i < r) (hj : j < c) :
    ((FrodoSpec.unpack little r c bytes)[i]!)[j]! =
      FrodoSpec.wordAt little bytes.toArray (i*c+j) :=
  matrix_get _ hi hj

theorem wordAt_take (little : Bool) (bytes : List Nat) (len i : Nat) (h : 2*i+1 < len) :
    FrodoSpec.wordAt little (bytes.take len).toArray i = FrodoSpec.wordAt little bytes.toArray i := by
  simp [FrodoSpec.wordAt, List.getElem!_eq_getElem?_getD,
    show 2*i < len by omega, h]

theorem wordAt_drop (little : Bool) (bytes : List Nat) (start i : Nat) :
    FrodoSpec.wordAt little (bytes.drop (2*start)).toArray i =
      FrodoSpec.wordAt little bytes.toArray (start+i) := by
  simp [FrodoSpec.wordAt, Nat.mul_add, Nat.add_assoc]

theorem unpack_part_get (little : Bool) (r c : Nat) (bytes : List Nat)
    (start i j : Nat) (hi : i < r) (hj : j < c) :
    ((FrodoSpec.unpack little r c ((bytes.drop (2*start)).take (2*(r*c))))[i]!)[j]! =
      FrodoSpec.wordAt little bytes.toArray (start+i*c+j) := by
  have hBound : (i+1)*c ≤ r*c := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hBound
  rw [unpack_get _ _ _ _ _ _ hi hj, wordAt_take _ _ _ _ (by omega), wordAt_drop, Nat.add_assoc]

private theorem wordAt_append_left (little : Bool) (a b : List Nat) (i : Nat)
    (h : 2*i+1 < a.length) :
    FrodoSpec.wordAt little (a ++ b).toArray i = FrodoSpec.wordAt little a.toArray i := by
  simp [FrodoSpec.wordAt, getElem!_append_left' _ _ _ h,
    getElem!_append_left' _ _ _ (show 2*i < a.length by omega)]

private theorem wordAt_append_right (little : Bool) (a b : List Nat) (start i : Nat)
    (h : a.length = 2*start) :
    FrodoSpec.wordAt little (a ++ b).toArray (start+i) = FrodoSpec.wordAt little b.toArray i := by
  rw [← wordAt_drop, ← h, List.drop_left]

private theorem wordBytes_length (little : Bool) (word : Nat) :
    (FrodoSpec.wordBytes little word).length = 2 := by
  cases little <;> rfl

private def packRow (little : Bool) (c : Nat) (f : Nat → Nat) : List Nat :=
  (List.ofFn (n := c) fun j => f j.val).flatMap (FrodoSpec.wordBytes little)

private theorem packRow_succ (little : Bool) (c : Nat) (f : Nat → Nat) :
    packRow little (c+1) f = FrodoSpec.wordBytes little (f 0) ++
      packRow little c (fun j => f (j+1)) := by
  simp only [packRow, List.ofFn_succ, List.flatMap_cons, Fin.val_zero, Fin.val_succ]

private theorem packRow_length (little : Bool) (c : Nat) (f : Nat → Nat) :
    (packRow little c f).length = 2*c := by
  induction c generalizing f with
  | zero => rfl
  | succ c ih => rw [packRow_succ, List.length_append, wordBytes_length, ih]; omega

private theorem packRow_word (little : Bool) (c : Nat) (f : Nat → Nat) (j : Nat) (hj : j < c) :
    FrodoSpec.wordAt little (packRow little c f).toArray j = f j := by
  induction c generalizing f j with
  | zero => omega
  | succ c ih =>
    rw [packRow_succ]
    cases j with
    | zero =>
      rw [wordAt_append_left _ _ _ _ (by rw [wordBytes_length]; decide)]
      exact (word_codec_roundtrips little 0 0 (f 0) (by decide)).1
    | succ j =>
      have h := wordAt_append_right little (FrodoSpec.wordBytes little (f 0))
        (packRow little c (fun j => f (j+1))) 1 j (wordBytes_length _ _)
      rw [show 1+j = j+1 by omega] at h
      rw [h]
      exact ih _ j (by omega)

private theorem pack_succ (little : Bool) (r c : Nat) (f : Nat → Nat → Nat) :
    FrodoSpec.pack little (FrodoSpec.matrix (r+1) c f) =
      packRow little c (f 0) ++ FrodoSpec.pack little (FrodoSpec.matrix r c (fun i => f (i+1))) := by
  simp only [FrodoSpec.pack, FrodoSpec.matrix, _root_.Array.toList_ofFn, List.ofFn_succ,
    List.flatMap_cons, Fin.val_zero, Fin.val_succ, packRow]

theorem pack_length (little : Bool) (r c : Nat) (f : Nat → Nat → Nat) :
    (FrodoSpec.pack little (FrodoSpec.matrix r c f)).length = 2*(r*c) := by
  induction r generalizing f with
  | zero => simp [FrodoSpec.pack, FrodoSpec.matrix]
  | succ r ih => rw [pack_succ, List.length_append, packRow_length, ih, Nat.add_mul, Nat.one_mul]; omega

private theorem pack_word (little : Bool) (r c : Nat) (f : Nat → Nat → Nat)
    (i j : Nat) (hi : i < r) (hj : j < c) :
    FrodoSpec.wordAt little (FrodoSpec.pack little (FrodoSpec.matrix r c f)).toArray (i*c+j) =
      f i j := by
  induction r generalizing f i with
  | zero => omega
  | succ r ih =>
    rw [pack_succ]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, wordAt_append_left _ _ _ _ (by rw [packRow_length]; omega)]
      exact packRow_word little c (f 0) j hj
    | succ i =>
      rw [Nat.succ_mul, show i*c+c+j = c+(i*c+j) by omega,
        wordAt_append_right _ _ _ _ _ (packRow_length _ _ _)]
      exact ih _ _ (by omega)

private theorem read_word_bytes (little : Bool) (l : List Nat) (i : Nat)
    (h0 : l[2*i]! < 256) (h1 : l[2*i+1]! < 256) :
    FrodoSpec.wordBytes little (FrodoSpec.wordAt little l.toArray i) =
      [l[2*i]!, l[2*i+1]!] := by
  cases little
  · simpa [FrodoSpec.wordAt] using (word_codec_roundtrips false l[2*i+1]! l[2*i]! 0 h1).2
  · simpa [FrodoSpec.wordAt] using (word_codec_roundtrips true l[2*i]! l[2*i+1]! 0 h0).2

private theorem pack_bytes_bounded (little : Bool) (r c : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ i < r, ∀ j < c, f i j < 65536) (b : Nat)
    (hb : b ∈ FrodoSpec.pack little (FrodoSpec.matrix r c f)) : b < 256 := by
  unfold FrodoSpec.pack at hb
  obtain ⟨row, hRow, hb⟩ := List.mem_flatMap.mp hb
  rw [FrodoSpec.matrix, _root_.Array.toList_ofFn, List.mem_ofFn] at hRow
  obtain ⟨i, rfl⟩ := hRow
  rw [_root_.Array.toList_ofFn, List.mem_flatMap] at hb
  obtain ⟨value, hValue, hm⟩ := hb
  rw [List.mem_ofFn] at hValue
  obtain ⟨j, rfl⟩ := hValue
  have h := hf i.val i.isLt j.val j.isLt
  cases little <;> simp [FrodoSpec.wordBytes] at hm <;>
    rcases hm with hm | hm <;> omega

/-- Equality of all decoded coefficients determines every byte of the exact
    width packing, since each pair of bytes encodes one canonical word. -/
theorem packed_bytes_eq (little : Bool) (r c : Nat) (f : Nat → Nat → Nat) (bytes : Slice U8)
    (hlen : bytes.length = 2*(r*c)) (hf : ∀ i < r, ∀ j < c, f i j < 65536)
    (hWords : ∀ i < r, ∀ j < c,
      FrodoSpec.wordAt little (bvals bytes).toArray (i*c+j) = f i j) :
    bvals bytes = FrodoSpec.pack little (FrodoSpec.matrix r c f) := by
  let packed := FrodoSpec.pack little (FrodoSpec.matrix r c f)
  have hL : (bvals bytes).length = 2*(r*c) := (bvals_length bytes).trans hlen
  have hP : packed.length = 2*(r*c) := pack_length little r c f
  have hByte (k : Nat) (hk : k < 2*(r*c)) : (bvals bytes)[k]! < 256 := by
    rw [bvals_get bytes k (by simpa [Slice.length, hlen] using hk)]
    exact (bytes.val[k]'(by simpa [Slice.length, hlen] using hk)).hBounds
  have hPacked (k : Nat) (hk : k < 2*(r*c)) : packed[k]! < 256 := by
    rw [getElem!_pos _ k (by omega)]
    exact pack_bytes_bounded little r c f hf _ (List.getElem_mem _)
  change bvals bytes = packed
  apply List.ext_getElem (hL.trans hP.symm)
  intro k hk hk'
  have kw : k/2 < r*c := by omega
  have hc : 0 < c := by
    by_contra hc
    have he : c = 0 := by omega
    simp [he] at kw
  have hi : k/2/c < r := (Nat.div_lt_iff_lt_mul hc).2 kw
  have hj : k/2%c < c := Nat.mod_lt _ hc
  have idx : k/2/c*c + k/2%c = k/2 := Nat.div_add_mod' _ _
  have eq := (hWords _ hi _ hj).trans (pack_word little r c f _ _ hi hj).symm
  rw [idx] at eq
  have hPair := congrArg (FrodoSpec.wordBytes little) eq
  rw [read_word_bytes _ _ _ (hByte _ (by omega)) (hByte _ (by omega)),
    read_word_bytes _ _ _ (hPacked _ (by omega)) (hPacked _ (by omega))] at hPair
  rw [← getElem!_pos (bvals bytes) k hk, ← getElem!_pos packed k hk']
  rcases List.cons.inj hPair with ⟨hEven, hOdd⟩
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simpa only [show 2*(k/2) = k by omega] using hEven
  · simpa only [show 2*(k/2)+1 = k by omega, List.cons.injEq, and_true] using hOdd

private theorem row_major_index_inj {c i j a b : Nat} (hj : j < c) (hb : b < c) :
    a*c+b = i*c+j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    have hlt : ∀ {x y}, x < y → x*c+c ≤ y*c := by
      intro x y hxy
      simpa [Nat.add_mul] using Nat.mul_le_mul_right c (show x+1 ≤ y by omega)
    have he : a = i := by
      rcases Nat.lt_trichotomy a i with hlt' | eq | hgt
      · have := hlt hlt'
        omega
      · exact eq
      · have := hlt hgt
        omega
    exact ⟨he, by simpa only [he, Nat.add_left_cancel_iff] using h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pack_row {r c : Usize} (little : Bool) (matrix : Array (Array U16 c) r)
    (bytes : Slice U8) (i j : Usize) (hi : i.val < r.val)
    (hlen : 2*(r.val*c.val) ≤ bytes.length) :
    pack_loop0_loop0 little matrix bytes i j ⦃ out => out.length = bytes.length ∧
      ∀ a < r.val, ∀ b < c.val,
        FrodoSpec.wordAt little (bvals out).toArray (a*c.val+b) =
          if a = i.val ∧ j.val ≤ b then coefficient matrix a b
          else FrodoSpec.wordAt little (bvals bytes).toArray (a*c.val+b) ⦄ := by
  unfold pack_loop0_loop0
  split
  · rename_i hlt
    have hj : j.val < c.val := hlt
    have hRow : i.val*c.val+c.val ≤ r.val*c.val := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right c.val (show i.val+1 ≤ r.val by omega)
    step as ⟨base, hBase⟩
    step as ⟨index, hIndex⟩
    step as ⟨row, hRowGet⟩
    step as ⟨word, hWord⟩
    step with write_word_value_spec little bytes index word (by omega) as ⟨written, hWritten, hWords⟩
    step as ⟨next, hNext⟩
    step with pack_row little matrix written i next hi (by omega) as ⟨out, hLen, hOut⟩
    refine ⟨hLen.trans hWritten, ?_⟩
    intro a ha b hb
    have hLenA : a*c.val+c.val ≤ r.val*c.val := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right c.val (show a+1 ≤ r.val by omega)
    rw [hOut a ha b hb, hNext, hWords _ (by omega), hIndex, hBase]
    simp only [row_major_index_inj hj hb]
    by_cases h : a = i.val ∧ b = j.val
    · obtain ⟨rfl, rfl⟩ := h
      simp only [true_and, Nat.not_succ_le_self, ite_false, le_refl, ite_true]
      rw [hWord, coefficient, getElem!_pos matrix.val i.val (by simpa using hi), ← hRowGet,
        getElem!_pos row.val j.val (by simpa using hj)]
    · have he : (a = i.val ∧ j.val+1 ≤ b) ↔ (a = i.val ∧ j.val ≤ b) := by
        by_cases eq : a = i.val
        · have : b ≠ j.val := fun he => h ⟨eq, he⟩
          simp [eq, show j.val+1 ≤ b ↔ j.val ≤ b by omega]
        · simp [eq]
      simp only [he, h, ↓reduceIte]
  · rename_i hge
    simp only [WP.spec_ok, true_and]
    intro a ha b hb
    have hj : c.val ≤ j.val := Nat.le_of_not_gt hge
    rw [ite_eq_right (by omega)]
termination_by c.val - j.val
decreasing_by scalar_decr_tac

private theorem pack_suffix {r c : Usize} (little : Bool) (matrix : Array (Array U16 c) r)
    (bytes : Slice U8) (i : Usize) (hlen : 2*(r.val*c.val) ≤ bytes.length) :
    pack_loop0 little matrix bytes i ⦃ out => out.length = bytes.length ∧
      ∀ a < r.val, ∀ b < c.val,
        FrodoSpec.wordAt little (bvals out).toArray (a*c.val+b) =
          if i.val ≤ a then coefficient matrix a b
          else FrodoSpec.wordAt little (bvals bytes).toArray (a*c.val+b) ⦄ := by
  unfold pack_loop0
  split
  · rename_i hi
    step with pack_row little matrix bytes i 0#usize hi hlen as ⟨written, hLen, hWritten⟩
    step as ⟨next, hNext⟩
    step with pack_suffix little matrix written next (by omega) as ⟨out, hOutLen, hOut⟩
    refine ⟨hOutLen.trans hLen, ?_⟩
    intro a ha b hb
    rw [hOut a ha b hb, hNext, hWritten a ha b hb]
    by_cases h : a = i.val
    · subst a
      simp
    · simp only [h, false_and, ↓reduceIte, show i.val+1 ≤ a ↔ i.val ≤ a by omega]
  · rename_i hge
    simp only [WP.spec_ok, true_and]
    intro a ha b hb
    have hg : r.val ≤ i.val := Nat.le_of_not_gt hge
    rw [ite_eq_right (by omega)]
termination_by r.val - i.val
decreasing_by scalar_decr_tac

/-- At the declared dimensions, every packed word is the canonical encoding
    of its matrix coefficient. -/
theorem pack_spec {r c : Usize} (little : Bool) (matrix : Array (Array U16 c) r)
    (bytes : Slice U8) (hlen : 2*(r.val*c.val) ≤ bytes.length) :
    pack little matrix bytes ⦃ out => out.length = bytes.length ∧
      ∀ a < r.val, ∀ b < c.val,
        FrodoSpec.wordAt little (bvals out).toArray (a*c.val+b) = coefficient matrix a b ⦄ := by
  simpa using pack_suffix little matrix bytes 0#usize hlen

/-- Packing into an exact-width buffer writes the complete spec encoding. -/
theorem pack_bytes_spec {r c : Usize} (little : Bool) (m : Array (Array U16 c) r)
    (bytes : Slice U8) (hlen : bytes.length = 2*(r.val*c.val)) :
    pack little m bytes ⦃ out => out.length = bytes.length ∧
      bvals out = FrodoSpec.pack little (matrixOf m) ⦄ := by
  apply WP.spec_mono (pack_spec little m bytes (by omega))
  rintro out ⟨hLen, hWords⟩
  refine ⟨hLen, packed_bytes_eq little r.val c.val (coefficient m) out
    (hLen.trans hlen) (fun i _ j _ => (m.val[i]!.val[j]!).hBounds) hWords⟩

end qum.frodokem
