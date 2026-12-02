import QumProofs.FrodoArithmetic
import QumProofs.FrodoCodec
import QumProofs.MldsaHash

open Aeneas Aeneas.Std Result

namespace qum.frodokem

abbrev Row := Array U16 1344#usize
abbrev Rectangle := Array Row 8#usize
abbrev Square := Array (Array U16 8#usize) 8#usize

private theorem val_n : N.val = 1344 := by simp [N]
private theorem val_width : WIDTH.val = 8 := by simp [WIDTH]

/-- One generated row uses the draft's little-endian counter, followed by
    the public seed and exactly 2688 SHAKE128 output bytes. -/
theorem generate_row_spec (seed : Slice U8) (i : Usize) (bytes : Array U8 2688#usize) (row : Row)
    (hs : seed.length = 16) (hi : i.val < 1344) :
    generate_row seed i bytes row ⦃ out result =>
      abytes out = FrodoSpec.aRowBytes (bvals seed) i.val ∧
      (∀ j < 1344, result.val[j]!.val = (FrodoSpec.aRow (bvals seed) i.val)[j]!) ⦄ := by
  unfold generate_row
  step as ⟨dst, back, hDst, hBack⟩
  step as ⟨index, hIndex⟩
  have hIdx : index.val = i.val := by
    rw [hIndex, UScalar.cast_val_eq]
    change i.val % 65536 = i.val
    omega
  have hLen : dst.length = 18 := by rw [Slice.length, hDst, Array.length_eq]; rfl
  step with write_word_spec true dst 0#usize index (by simp [hLen]) as ⟨written, hWritten, hWrite⟩
  step as ⟨dst2, back2, hDst2, hBack2⟩
  have hLen2 : dst2.length = 18 := by rw [Slice.length, hDst2, Array.length_eq]; rfl
  step with copy_bytes_spec dst2 2#usize seed (by scalar_tac) as ⟨copied, hCopied⟩
  have hDstBytes : abytes (back written) = (bvals dst).setSlice! 0 (FrodoSpec.wordBytes true i.val) := by
    rw [hBack, abytes_from_slice _ _ (hWritten.trans hLen : written.val.length = (18#usize).val),
      hWrite, hIdx]
  have hc := copy_into (back written) dst2 copied seed 2 hDst2 hCopied
  step as ⟨input, hInput⟩
  have hIn : bvals input = FrodoSpec.wordBytes true i.val ++ bvals seed := by
    rw [hInput, bvals_to_slice, hBack2, abytes_from_slice _ _ hc.2, hc.1, hDstBytes]
    have hw : (FrodoSpec.wordBytes true i.val).length = 2 := rfl
    rw [← hw]
    apply fill2
    rw [hw, bvals_length, bvals_length, hLen, hs]
  step as ⟨dst3, back3, hDst3, hBack3⟩
  have hLen3 : dst3.length = 2688 := by rw [Slice.length, hDst3, Array.length_eq]; rfl
  step with keccak.shake128_spec input dst3 as ⟨raw, hRaw, hShake⟩
  step as ⟨rawSlice, hRawSlice⟩
  have hSize : rawSlice.length = 2688 := by
    rw [hRawSlice]
    simp [Slice.length, Array.to_slice]
  have hout : abytes (back3 raw) = FrodoSpec.aRowBytes (bvals seed) i.val := by
    rw [hBack3, abytes_from_slice _ _ (hRaw.trans hLen3 : raw.val.length = (2688#usize).val),
      hShake, hIn, hLen3]
    rfl
  step with unpack_row_spec true rawSlice 0#usize row (by scalar_tac) as ⟨result, hResult⟩
  refine ⟨hout, ?_⟩
  intro j hj
  rw [hResult j hj, hRawSlice, bvals_to_slice, hout]
  rw [getElem!_pos (FrodoSpec.aRow (bvals seed) i.val) j (by simpa [FrodoSpec.aRow, FrodoSpec.n])]
  simp [FrodoSpec.aRow]

private theorem row_update {r c : Usize} (a : Array (Array U16 c) r)
    (i : Usize) (b : Array U16 c) (k : Nat) (hk : k < r.val) :
    (a.set i b).val[k]! = if k = i.val then b else a.val[k]! := by
  have h : k < a.val.length := by simpa
  rw [Array.set_val_eq, getElem!_pos (a.val.set i.val b) k (by simpa using h)]
  by_cases he : k = i.val
  · subst k
    simp
  · rw [ite_eq_right he, List.getElem_set_ne (Ne.symm he), getElem!_pos a.val _ h]

private theorem sa_rows (secret product : Rectangle) (row : Row) (i j : Usize)
    (hi : i.val < 1344) :
    product_sa_loop0_loop0 secret product row i j ⦃ result =>
      ∀ a < 8, ∀ b < 1344, coefficient result a b =
        if j.val ≤ a then
          (coefficient product a b + row.val[b]!.val * coefficient secret a i.val) % FrodoSpec.q
        else coefficient product a b ⦄ := by
  unfold product_sa_loop0_loop0
  split
  · rename_i hlt
    have hj : j.val < 8 := by
      have : j.val < WIDTH.val := hlt
      simpa only [val_width] using this
    step as ⟨pr, back, hPr, hBack⟩
    step as ⟨sr, hSr⟩
    step as ⟨factor, hFactor⟩
    step with add_scaled_row_spec pr row factor as ⟨updated, hUpdated⟩
    step as ⟨next, hNext⟩
    step with sa_rows secret (back updated) row i next hi as ⟨result, hResult⟩
    rename_i a ha b hb
    rw [hResult a ha b hb, hNext, hBack]
    have hr : coefficient (product.set j updated) a b =
        if a = j.val then updated.val[b]!.val else coefficient product a b := by
      unfold coefficient
      rw [row_update _ _ _ _ ha]
      split <;> rfl
    rw [hr]
    by_cases he : a = j.val
    · subst a
      simp only [ite_eq_right (Nat.not_succ_le_self _), le_refl, ite_true]
      rw [hUpdated b hb, hPr, hFactor, hSr]
      unfold coefficient
      rw [getElem!_pos product.val _ (by simpa using hj),
        getElem!_pos secret.val _ (by simpa using hj)]
      rw [getElem!_pos ((secret.val[j.val]'(by simpa using hj)).val) i.val (by simpa using hi)]
    · simp only [ite_eq_right he, show j.val + 1 ≤ a ↔ j.val ≤ a by omega]
  · rename_i hge
    have hj : 8 ≤ j.val := by
      have : ¬j.val < WIDTH.val := hge
      rw [val_width] at this
      omega
    simp only [WP.spec_ok]
    intro a ha b hb
    rw [ite_eq_right (by omega)]
termination_by 8 - j.val
decreasing_by scalar_decr_tac

def saPrefix (secret : Rectangle) (error : Rectangle) (seed : Slice U8) (count i j : Nat) :=
  (coefficient error i j + FrodoSpec.dotPrefix
    (fun k => (FrodoSpec.aRow (bvals seed) k)[j]!)
    (fun k => coefficient secret i k) count) % FrodoSpec.q

/-- After `i` generated rows, each accumulator is the original error
    plus the first `i` terms of its matrix product. -/
theorem product_sa_prefix_spec (work : Workspace) (err : Rectangle) (seed : Slice U8) (i : Usize)
    (hs : seed.length = 16) (hi : i.val ≤ 1344)
    (hPrefix : ∀ a < 8, ∀ b < 1344,
      coefficient work.product a b = saPrefix work.secret err seed i.val a b) :
    product_sa_loop0 work seed i ⦃ result => result.secret = work.secret ∧
      (∀ a < 8, ∀ b < 1344,
        coefficient result.product a b = saPrefix work.secret err seed 1344 a b) ⦄ := by
  unfold product_sa_loop0
  split
  · rename_i hlt
    have hin : i.val < 1344 := by
      have : i.val < N.val := hlt
      simpa only [val_n] using this
    step with generate_row_spec seed i work.row_bytes work.row hs hin as ⟨bytes, row, _, hRow⟩
    step with sa_rows work.secret work.product row i 0#usize hin as ⟨a, ha⟩
    step as ⟨next, hNext⟩
    step with product_sa_prefix_spec { work with product := a, row := row, row_bytes := bytes }
      err seed next hs (by omega) (by
        intro x hx y hy
        have h := ha x hx y hy
        simp only [Nat.zero_le, ite_true] at h
        rw [h, hPrefix x hx y hy, hRow y hy]
        simp only [saPrefix, hNext, FrodoSpec.dotPrefix, Nat.mod_add_mod, Nat.add_assoc])
    exact ⟨result_post, result_post1⟩
  · rename_i hge
    have hf : i.val = 1344 := by
      have : ¬i.val < N.val := hge
      rw [val_n] at this
      omega
    simp only [WP.spec_ok, true_and]
    simpa only [hf] using hPrefix
termination_by 1344 - i.val
decreasing_by scalar_decr_tac

theorem product_sa_spec (work : Workspace) (seed : Slice U8) (hs : seed.length = 16) :
    product_sa work seed ⦃ result => result.secret = work.secret ∧
      (∀ a < 8, ∀ b < 1344,
        coefficient result.product a b = saPrefix work.secret work.product seed 1344 a b) ⦄ := by
  apply product_sa_prefix_spec work work.product seed _ hs (by decide)
  intro a ha b hb
  have h : coefficient work.product a b < 65536 := (work.product.val[a]!.val[b]!).hBounds
  simpa [saPrefix, FrodoSpec.dotPrefix, FrodoSpec.q] using (Nat.mod_eq_of_lt h).symm

private theorem sb_rows (secret : Rectangle) (product : Square) (row : Array U16 8#usize) (i j : Usize)
    (hi : i.val < 1344) :
    product_sb_loop0_loop0 secret product i row j ⦃ result =>
      ∀ a < 8, ∀ b < 8, coefficient result a b =
        if j.val ≤ a then
          (coefficient product a b + row.val[b]!.val * coefficient secret a i.val) % FrodoSpec.q
        else coefficient product a b ⦄ := by
  unfold product_sb_loop0_loop0
  split
  · rename_i hlt
    have hj : j.val < 8 := by
      have : j.val < WIDTH.val := hlt
      simpa only [val_width] using this
    step as ⟨pr, back, hPr, hBack⟩
    step as ⟨sr, hSr⟩
    step as ⟨factor, hFactor⟩
    step with add_scaled_row_spec pr row factor as ⟨updated, hUpdated⟩
    step as ⟨next, hNext⟩
    step with sb_rows secret (back updated) row i next hi as ⟨result, hResult⟩
    rename_i a ha b hb
    rw [hResult a ha b hb, hNext, hBack]
    have hr : coefficient (product.set j updated) a b =
        if a = j.val then updated.val[b]!.val else coefficient product a b := by
      unfold coefficient
      rw [row_update _ _ _ _ ha]
      split <;> rfl
    rw [hr]
    by_cases he : a = j.val
    · subst a
      simp only [ite_eq_right (Nat.not_succ_le_self _), le_refl, ite_true]
      rw [hUpdated b hb, hPr, hFactor, hSr]
      unfold coefficient
      rw [getElem!_pos product.val _ (by simpa using hj),
        getElem!_pos secret.val _ (by simpa using hj)]
      rw [getElem!_pos ((secret.val[j.val]'(by simpa using hj)).val) i.val (by simpa using hi)]
    · simp only [ite_eq_right he, show j.val + 1 ≤ a ↔ j.val ≤ a by omega]
  · rename_i hge
    have hj : 8 ≤ j.val := by
      have : ¬j.val < WIDTH.val := hge
      rw [val_width] at this
      omega
    simp only [WP.spec_ok]
    intro a ha b hb
    rw [ite_eq_right (by omega)]
termination_by 8 - j.val
decreasing_by scalar_decr_tac

def sbPrefix (secret : Rectangle) (error : Square) (packed : Slice U8) (count i j : Nat) :=
  (coefficient error i j + FrodoSpec.dotPrefix
    (fun k => FrodoSpec.wordAt false (bvals packed).toArray (8*k+j))
    (fun k => coefficient secret i k) count) % FrodoSpec.q

/-- The smaller product streams the packed public key in row order. Every
    update adds exactly the corresponding term to each accumulator. -/
theorem product_sb_prefix_spec (secret : Rectangle) (product error : Square)
    (packed : Slice U8) (i : Usize) (hlen : 21504 ≤ packed.length) (hi : i.val ≤ 1344)
    (hPrefix : ∀ a < 8, ∀ b < 8,
      coefficient product a b = sbPrefix secret error packed i.val a b) :
    product_sb_loop0 secret packed product i ⦃ result =>
      ∀ a < 8, ∀ b < 8,
        coefficient result a b = sbPrefix secret error packed 1344 a b ⦄ := by
  unfold product_sb_loop0
  split
  · rename_i hlt
    have hin : i.val < 1344 := by simpa only [val_n] using (show i.val < N.val from hlt)
    have hw := val_width
    step as ⟨offset, hOffset⟩
    step with unpack_row_spec false packed offset (Array.repeat 8#usize 0#u16) (by scalar_tac)
      as ⟨row, hRow⟩
    step with sb_rows secret product row i 0#usize hin as ⟨updated, hUpdated⟩
    step as ⟨next, hNext⟩
    step with product_sb_prefix_spec secret updated error packed next hlen (by omega) (by
      intro a ha b hb
      have h := hUpdated a ha b hb
      simp only [Nat.zero_le, ite_true] at h
      rw [h, hPrefix a ha b hb, hRow b hb, hOffset, hw, Nat.mul_comm i.val]
      simp only [sbPrefix, hNext, FrodoSpec.dotPrefix, Nat.mod_add_mod, Nat.add_assoc])
    exact result_post _ a_post _ b_post
  · rename_i hge
    have hf : i.val = 1344 := by
      have : ¬i.val < N.val := hge
      rw [val_n] at this
      omega
    simp only [WP.spec_ok]
    simpa only [hf] using hPrefix
termination_by 1344 - i.val
decreasing_by scalar_decr_tac

theorem product_sb_spec (secret : Rectangle) (packed : Slice U8) (error : Square)
    (hlen : 21504 ≤ packed.length) :
    product_sb secret packed error ⦃ result => ∀ a < 8, ∀ b < 8,
      coefficient result a b = sbPrefix secret error packed 1344 a b ⦄ := by
  apply product_sb_prefix_spec secret error error packed _ hlen (by decide)
  intro a ha b hb
  have h : coefficient error a b < 65536 := (error.val[a]!.val[b]!).hBounds
  simpa [sbPrefix, FrodoSpec.dotPrefix, FrodoSpec.q] using (Nat.mod_eq_of_lt h).symm

private theorem dotPrefix_congr (a b a' b' : Nat → Nat) (n : Nat)
    (ha : ∀ i < n, a i = a' i) (hb : ∀ i < n, b i = b' i) :
    FrodoSpec.dotPrefix a b n = FrodoSpec.dotPrefix a' b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [FrodoSpec.dotPrefix]
    rw [ih (fun i h => ha i (by omega)) (fun i h => hb i (by omega)),
      ha n (by omega), hb n (by omega)]

private theorem dotPrefix_congr_left (a a' b : Nat → Nat) (n : Nat)
    (h : ∀ i < n, a i = a' i) :
    FrodoSpec.dotPrefix a b n = FrodoSpec.dotPrefix a' b n :=
  dotPrefix_congr a b a' b n h (fun _ _ => rfl)

/-- The keygen error uses the same backing storage as E' but is
    interpreted in row-major order with eight columns. -/
def asCoefficient (st error : Rectangle) (row : Nat → Nat) (i j : Nat) :=
  let off := 8*i+j
  (coefficient error (off / 1344) (off % 1344) +
    FrodoSpec.dotPrefix row (fun k => coefficient st j k) 1344) % FrodoSpec.q

private theorem as_row (st error : Rectangle) (row : Row) (bytes : Slice U8)
    (i j : Usize) (hi : i.val < 1344) (hlen : 21504 ≤ bytes.length) :
    product_as_loop0_loop0 st error row bytes i j ⦃ out => out.length = bytes.length ∧
      ∀ a < 1344, ∀ b < 8,
        FrodoSpec.wordAt false (bvals out).toArray (8*a+b) =
          if a = i.val ∧ j.val ≤ b then asCoefficient st error (fun k => row.val[k]!.val) a b
          else FrodoSpec.wordAt false (bvals bytes).toArray (8*a+b) ⦄ := by
  have hn := val_n
  have hw := val_width
  unfold product_as_loop0_loop0
  split
  · rename_i hlt
    have hj : j.val < 8 := by simpa only [hw] using (show j.val < WIDTH.val from hlt)
    step as ⟨base, hBase⟩
    step as ⟨off, hOff⟩
    have hOff' : off.val = 8*i.val+j.val := by rw [hOff, hBase, hw, Nat.mul_comm]
    step as ⟨er, hEr⟩
    step as ⟨ec, hEc⟩
    have her : er.val < 8 := by rw [hEr, hn, hOff']; omega
    have hec : ec.val < 1344 := by rw [hEc, hn]; omega
    step as ⟨eRow, hERow⟩
    step as ⟨e, hE⟩
    step as ⟨sRow, hSRow⟩
    step with dot_row_spec row sRow as ⟨dot, hDot⟩
    step as ⟨sum, hSum⟩
    step with write_word_value_spec false bytes off sum (by omega) as ⟨written, hWritten, hWords⟩
    step as ⟨next, hNext⟩
    step with as_row st error row written i next hi (by omega) as ⟨out, hOutLen, hOut⟩
    refine ⟨hOutLen.trans hWritten, ?_⟩
    intro a ha b hb
    rw [hOut a ha b hb, hNext, hWords _ (by omega), hOff']
    have hinj : 8*a+b = 8*i.val+j.val ↔ a = i.val ∧ b = j.val := by omega
    simp only [hinj]
    by_cases h : a = i.val ∧ b = j.val
    · obtain ⟨rfl, rfl⟩ := h
      simp only [true_and, Nat.not_succ_le_self, ite_false, le_refl, ite_true]
      have hs : st.val[j.val]! = sRow := by
        rw [getElem!_pos st.val j.val (by simpa using hj), hSRow]
      have he : coefficient error er.val ec.val = e.val := by
        rw [coefficient, getElem!_pos error.val er.val (by simpa using her), ← hERow,
          getElem!_pos eRow.val ec.val (by simpa using hec), hE]
      have hE' := he
      rw [hEr, hEc, hn, hOff'] at hE'
      rw [hSum, core.num.U16.wrapping_add_val_eq, hDot, asCoefficient, hE']
      simp only [FrodoSpec.n, FrodoSpec.q, UScalar.size_def, UScalarTy.numBits, coefficient, hs]
      norm_num only [Nat.reducePow]
      rw [Nat.add_mod_mod]
    · have he : (a = i.val ∧ j.val+1 ≤ b) ↔ (a = i.val ∧ j.val ≤ b) := by omega
      simp only [he, h, ↓reduceIte]
  · rename_i hge
    have hj : 8 ≤ j.val := by
      have : ¬j.val < WIDTH.val := hge
      rw [hw] at this
      omega
    simp only [WP.spec_ok, true_and]
    intro a ha b hb
    rw [ite_eq_right (by omega)]
termination_by 8 - j.val
decreasing_by scalar_decr_tac

private theorem as_suffix (work : Workspace) (seed bytes : Slice U8) (i : Usize)
    (hs : seed.length = 16) (hlen : 21504 ≤ bytes.length) :
    product_as_loop0 work seed bytes i ⦃ result out =>
      result.secret = work.secret ∧ result.product = work.product ∧ out.length = bytes.length ∧
      ∀ a < 1344, ∀ b < 8, FrodoSpec.wordAt false (bvals out).toArray (8*a+b) =
        if i.val ≤ a then asCoefficient work.secret work.product
          (fun k => (FrodoSpec.aRow (bvals seed) a)[k]!) a b
        else FrodoSpec.wordAt false (bvals bytes).toArray (8*a+b) ⦄ := by
  unfold product_as_loop0
  split
  · rename_i hlt
    have hi : i.val < 1344 := by simpa only [val_n] using (show i.val < N.val from hlt)
    step with generate_row_spec seed i work.row_bytes work.row hs hi as ⟨raw, row, _, hRow⟩
    step with as_row work.secret work.product row bytes i 0#usize hi hlen as ⟨written, hLen, hWrite⟩
    step as ⟨next, hNext⟩
    step with as_suffix {work with row := row, row_bytes := raw} seed written next hs (by omega)
      as ⟨result, out, hSecret, hProduct, hOutLen, hOut⟩
    refine ⟨hSecret, hProduct, hOutLen.trans hLen, ?_⟩
    intro a ha b hb
    rw [hOut a ha b hb, hNext]
    have hWritten := hWrite a ha b hb
    simp only [Nat.zero_le, and_true] at hWritten
    rw [hWritten]
    by_cases he : a = i.val
    · subst a
      simp only [Nat.not_succ_le_self, ite_false, ite_true, le_refl]
      unfold asCoefficient
      rw [dotPrefix_congr_left _ _ _ _ hRow]
    · simp only [he, ↓reduceIte, show i.val+1 ≤ a ↔ i.val ≤ a by omega]
  · rename_i hge
    have hi : 1344 ≤ i.val := by
      have : ¬i.val < N.val := hge
      rw [val_n] at this
      omega
    simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
    intro a ha b hb
    rw [ite_eq_right (by omega)]
termination_by 1344 - i.val
decreasing_by scalar_decr_tac

/-- The streamed keygen product writes the packed A·S+E coefficients. -/
theorem product_as_spec (work : Workspace) (seed bytes : Slice U8)
    (hs : seed.length = 16) (hlen : 21504 ≤ bytes.length) :
    product_as work seed bytes ⦃ result out =>
      result.secret = work.secret ∧ result.product = work.product ∧ out.length = bytes.length ∧
      ∀ a < 1344, ∀ b < 8, FrodoSpec.wordAt false (bvals out).toArray (8*a+b) =
        asCoefficient work.secret work.product (fun k => (FrodoSpec.aRow (bvals seed) a)[k]!) a b ⦄ := by
  simpa using as_suffix work seed bytes 0#usize hs hlen

private theorem load_secret_rows (work : Workspace) (st : Slice U8) (i : Usize)
    (hlen : 21504 ≤ st.length) :
    recover_product_loop0 work st i ⦃ out => ∀ a < 8, ∀ b < 1344,
      coefficient out.secret a b =
        if i.val ≤ a then FrodoSpec.wordAt true (bvals st).toArray (1344*a+b)
        else coefficient work.secret a b ⦄ := by
  have hn := val_n
  unfold recover_product_loop0
  split
  · rename_i hlt
    have hi : i.val < 8 := by simpa only [val_width] using (show i.val < WIDTH.val from hlt)
    step as ⟨offset, hOffset⟩
    step as ⟨row, back, hRow, hBack⟩
    step with unpack_row_spec true st offset row (by scalar_tac) as ⟨unpacked, hUnpacked⟩
    step as ⟨next, hNext⟩
    step with load_secret_rows {work with secret := back unpacked} st next hlen as ⟨out, hOut⟩
    rename_i a ha b hb
    rw [hOut a ha b hb, hNext, hBack]
    have hc : coefficient (work.secret.set i unpacked) a b =
        if a = i.val then unpacked.val[b]!.val else coefficient work.secret a b := by
      unfold coefficient
      rw [row_update _ _ _ _ ha]
      split <;> rfl
    rw [hc]
    by_cases he : a = i.val
    · subst a
      simp only [Nat.not_succ_le_self, ite_false, le_refl, ite_true]
      rw [hUnpacked b hb, hOffset, hn, Nat.mul_comm i.val]
    · simp only [he, ↓reduceIte, show i.val+1 ≤ a ↔ i.val ≤ a by omega]
  · rename_i hge
    have hi : 8 ≤ i.val := by
      have : ¬i.val < WIDTH.val := hge
      rw [val_width] at this
      omega
    simp only [WP.spec_ok]
    intro a ha b hb
    rw [ite_eq_right (by omega)]
termination_by 8 - i.val
decreasing_by scalar_decr_tac

private def recoverCoefficient (secret : Rectangle) (ct : Slice U8) (row : Nat → Nat) (i j : Nat) :=
  let c := FrodoSpec.wordAt false (bvals ct).toArray (10752+8*i+j)
  (c + FrodoSpec.q - FrodoSpec.dotPrefix row (fun k => coefficient secret j k) 1344 % FrodoSpec.q) %
    FrodoSpec.q

private theorem put_coefficient (m : Square) (i j : Usize) (a b : Nat)
    (ha : a < 8) (hb : b < 8) (v : U16) :
    coefficient (m.set i (m.val[i.val]!.set j v)) a b =
      if a = i.val ∧ b = j.val then v.val else coefficient m a b := by
  unfold coefficient
  rw [row_update m i _ a ha]
  by_cases h : a = i.val
  · subst a
    simp only [ite_true, true_and]
    have hh : b < m.val[i.val]!.val.length := by simpa
    rw [Array.set_val_eq, getElem!_pos _ b (by simpa using hh)]
    by_cases he : b = j.val
    · subst b
      simp
    · rw [List.getElem_set_ne (Ne.symm he), ite_eq_right he,
        getElem!_pos m.val[i.val]!.val b hh]
  · simp [h]

private theorem recover_row (secret : Rectangle) (row : Row) (ct : Slice U8)
    (message : Square) (i j : Usize) (hi : i.val < 8) (hlen : 21632 ≤ ct.length) :
    recover_product_loop1_loop0 secret row ct message i j ⦃ out =>
      ∀ a < 8, ∀ b < 8, coefficient out a b =
        if a = i.val ∧ j.val ≤ b then recoverCoefficient secret ct (fun k => row.val[k]!.val) a b
        else coefficient message a b ⦄ := by
  have hw := val_width
  unfold recover_product_loop1_loop0
  split
  · rename_i hlt
    have hj : j.val < 8 := by simpa only [hw] using (show j.val < WIDTH.val from hlt)
    have hc1 : C1_LEN ⦃ len => len.val = 21504 ⦄ := by unfold C1_LEN N WIDTH; step*
    step with hc1 as ⟨len, hLen⟩
    step as ⟨start, hStart⟩
    step as ⟨stride, hStride⟩
    step as ⟨base, hBase⟩
    step as ⟨idx, hIdx⟩
    have hIdx' : idx.val = 10752+8*i.val+j.val := by
      rw [hIdx, hBase, hStart, hLen, hStride, hw, Nat.mul_comm i.val]
    step with read_word_spec false ct idx (by omega) as ⟨c, hC⟩
    step as ⟨sr, hSr⟩
    step with dot_row_spec row sr as ⟨dot, hDot⟩
    step as ⟨word, hWord⟩
    step as ⟨mr, back, hMr, hBack⟩
    step as ⟨mr', hMr'⟩
    step as ⟨next, hNext⟩
    step with recover_row secret row ct (back mr') i next hi hlen as ⟨out, hOut⟩
    rename_i a ha b hb
    rw [hOut a ha b hb, hNext, hBack, hMr']
    have hm : mr = message.val[i.val]! := by
      rw [getElem!_pos message.val _ (by simpa using hi), hMr]
    rw [hm, put_coefficient _ _ _ _ _ ha hb]
    by_cases he : a = i.val ∧ b = j.val
    · obtain ⟨rfl, rfl⟩ := he
      simp only [true_and, Nat.not_succ_le_self, ite_false, le_refl, ite_true]
      have hs : secret.val[j.val]! = sr := by
        rw [getElem!_pos secret.val _ (by simpa using hj), hSr]
      rw [hWord, core.num.U16.wrapping_sub_val_eq]
      simp only [UScalar.size_def, UScalarTy.numBits,
        show 2^16 = 65536 by decide, hC, hIdx', hDot, FrodoSpec.n,
        recoverCoefficient, coefficient, hs, FrodoSpec.q]
      congr 1
      omega
    · have he' : (a = i.val ∧ j.val+1 ≤ b) ↔ (a = i.val ∧ j.val ≤ b) := by omega
      simp only [he', he, ↓reduceIte]
  · rename_i hge
    have hj : 8 ≤ j.val := by
      have : ¬j.val < WIDTH.val := hge
      rw [hw] at this
      omega
    simp only [WP.spec_ok]
    intro a ha b hb
    rw [ite_eq_right (by omega)]
termination_by 8 - j.val
decreasing_by scalar_decr_tac

private theorem recover_suffix (work : Workspace) (ct : Slice U8) (message : Square) (i : Usize)
    (hlen : 21632 ≤ ct.length) :
    recover_product_loop1 work ct message i ⦃ result out =>
      result.secret = work.secret ∧ ∀ a < 8, ∀ b < 8,
        coefficient out a b = if i.val ≤ a then
          recoverCoefficient work.secret ct
            (fun k => FrodoSpec.wordAt false (bvals ct).toArray (1344*a+k)) a b
        else coefficient message a b ⦄ := by
  have hn := val_n
  unfold recover_product_loop1
  split
  · rename_i hlt
    have hi : i.val < 8 := by simpa only [val_width] using (show i.val < WIDTH.val from hlt)
    step as ⟨offset, hOffset⟩
    step with unpack_row_spec false ct offset work.row (by scalar_tac) as ⟨row, hRow⟩
    step with recover_row work.secret row ct message i 0#usize hi hlen as ⟨updated, hUpdated⟩
    step as ⟨next, hNext⟩
    step with recover_suffix {work with row := row} ct updated next hlen as ⟨result, out, hSecret, hOut⟩
    refine ⟨hSecret, ?_⟩
    intro a ha b hb
    rw [hOut a ha b hb, hNext]
    have h := hUpdated a ha b hb
    simp only [Nat.zero_le, and_true] at h
    rw [h]
    by_cases he : a = i.val
    · subst a
      simp only [Nat.not_succ_le_self, ite_false, ite_true, le_refl]
      unfold recoverCoefficient
      rw [dotPrefix_congr_left _ _ _ _ (by
        intro k hk
        rw [hRow k hk, hOffset, hn, Nat.mul_comm i.val])]
    · simp only [he, ↓reduceIte, show i.val+1 ≤ a ↔ i.val ≤ a by omega]
  · rename_i hge
    have hi : 8 ≤ i.val := by
      have : ¬i.val < WIDTH.val := hge
      rw [val_width] at this
      omega
    simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
    intro a ha b hb
    rw [ite_eq_right (by omega)]
termination_by 8 - i.val
decreasing_by scalar_decr_tac

/-- Decapsulation unpacks each row and computes C − B'·S in the ring.
    The workspace copy of the expanded key's coefficients is zeroed. -/
theorem recover_product_spec (work : Workspace) (st ct : Slice U8) (message : Square)
    (hs : 21504 ≤ st.length) (hc : 21632 ≤ ct.length) :
    recover_product work st ct message ⦃ result out =>
      result.secret = Array.repeat 8#usize (Array.repeat 1344#usize 0#u16) ∧
      ∀ i < 8, ∀ j < 8, coefficient out i j =
        (FrodoSpec.wordAt false (bvals ct).toArray (10752+8*i+j) + FrodoSpec.q -
          FrodoSpec.dotPrefix
            (fun k => FrodoSpec.wordAt false (bvals ct).toArray (1344*i+k))
            (fun k => FrodoSpec.wordAt true (bvals st).toArray (1344*j+k)) 1344 % FrodoSpec.q) %
          FrodoSpec.q ⦄ := by
  unfold recover_product
  step with load_secret_rows work st 0#usize hs as ⟨loaded, hLoaded⟩
  step with recover_suffix loaded ct message 0#usize hc as ⟨done, out, _, hOut⟩
  simp only [primitives.wipe_matrix, bind_ok, WP.spec_ok, WP.uncurry'_pair, true_and]
  intro i hi j hj
  have h := hOut i hi j hj
  simp only [Nat.zero_le, ite_true] at h
  rw [h, recoverCoefficient]
  rw [dotPrefix_congr _ _ _ _ _ (fun _ _ => rfl) (by
    intro k hk
    simpa only [Nat.zero_le, ite_true] using hLoaded j hj k hk)]

private theorem gen_get (seed : List Nat) (i : Nat) (hi : i < 1344) :
    (FrodoSpec.gen seed)[i]! = FrodoSpec.aRow seed i := by
  unfold FrodoSpec.gen
  rw [getElem!_pos _ _ (by simpa [FrodoSpec.n] using hi), _root_.Array.getElem_ofFn]

private theorem dotPrefix_comm (a b : Nat → Nat) (n : Nat) :
    FrodoSpec.dotPrefix a b n = FrodoSpec.dotPrefix b a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FrodoSpec.dotPrefix, FrodoSpec.dotPrefix, ih, Nat.mul_comm]

private theorem mulAdd_matrix (r c : Nat) (a b e : FrodoSpec.Matrix) :
    FrodoSpec.mulAdd r c a b e = FrodoSpec.matrix r c (fun i j =>
      (FrodoSpec.dotPrefix (fun k => (a[i]!)[k]!) (fun k => (b[k]!)[j]!) 1344 +
        (e[i]!)[j]!) % FrodoSpec.q) := by
  unfold FrodoSpec.mulAdd
  apply matrix_congr
  intro i hi j hj
  unfold FrodoSpec.dot FrodoSpec.transpose
  have h := dotPrefix_congr (fun k => (a[i]!)[k]!)
    (fun k => ((FrodoSpec.matrix c FrodoSpec.n (fun j k => (b[k]!)[j]!))[j]!)[k]!)
    (fun k => (a[i]!)[k]!) (fun k => (b[k]!)[j]!) FrodoSpec.n
    (fun _ _ => rfl) (fun k hk => matrix_get _ hj hk)
  rw [h]
  rfl

theorem product_sa_matrix_spec (work : Workspace) (seed : Slice U8) (hs : seed.length = 16) :
    product_sa work seed ⦃ out => out.secret = work.secret ∧
      matrixOf out.product = FrodoSpec.mulAdd 8 1344
        (matrixOf work.secret) (FrodoSpec.gen (bvals seed)) (matrixOf work.product) ⦄ := by
  apply WP.spec_mono (product_sa_spec work seed hs)
  rintro out ⟨hSecret, hProduct⟩
  refine ⟨hSecret, ?_⟩
  rw [mulAdd_matrix]
  apply matrix_congr
  intro i hi j hj
  change i < 8 at hi
  change j < 1344 at hj
  rw [matrixOf_get work.product hi hj, hProduct i hi j hj, saPrefix, Nat.add_comm, dotPrefix_comm]
  have h := dotPrefix_congr (fun k => coefficient work.secret i k)
    (fun k => (FrodoSpec.aRow (bvals seed) k)[j]!)
    (fun k => ((matrixOf work.secret)[i]!)[k]!) (fun k => ((FrodoSpec.gen (bvals seed))[k]!)[j]!)
    1344 (fun k hk => (matrixOf_get work.secret hi hk).symm)
    (fun k hk => congrArg (fun row : _root_.Array Nat => row[j]!) (gen_get _ k hk).symm)
  rw [h]

theorem product_sb_matrix_spec (secret : Rectangle) (packed : Slice U8) (err : Square)
    (hlen : 21504 ≤ packed.length) :
    product_sb secret packed err ⦃ out =>
      matrixOf out = FrodoSpec.mulAdd 8 8 (matrixOf secret)
        (FrodoSpec.unpack false 1344 8 (bvals packed)) (matrixOf err) ⦄ := by
  apply WP.spec_mono (product_sb_spec secret packed err hlen)
  intro out hProduct
  rw [mulAdd_matrix]
  apply matrix_congr
  intro i hi j hj
  change i < 8 at hi
  change j < 8 at hj
  rw [matrixOf_get err hi hj, hProduct i hi j hj, sbPrefix, Nat.add_comm, dotPrefix_comm]
  have h := dotPrefix_congr (fun k => coefficient secret i k)
    (fun k => FrodoSpec.wordAt false (bvals packed).toArray (8*k+j))
    (fun k => ((matrixOf secret)[i]!)[k]!)
    (fun k => ((FrodoSpec.unpack false 1344 8 (bvals packed))[k]!)[j]!)
    1344 (fun k hk => (matrixOf_get secret hi hk).symm) (fun k hk => by
      rw [unpack_get _ _ _ _ _ _ hk hj, Nat.mul_comm k 8])
  rw [h]

theorem product_as_bytes_spec (work : Workspace) (seed dst : Slice U8)
    (hs : seed.length = 16) (hlen : dst.length = 21504) :
    product_as work seed dst ⦃ _ out => out.length = 21504 ∧
      bvals out = FrodoSpec.pack false (FrodoSpec.mulAdd 1344 8
        (FrodoSpec.gen (bvals seed)) (FrodoSpec.transpose 8 1344 (matrixOf work.secret))
        (FrodoSpec.matrix 1344 8 fun i j =>
          coefficient work.product ((8*i+j)/1344) ((8*i+j)%1344))) ⦄ := by
  apply WP.spec_mono (product_as_spec work seed dst hs (by omega))
  rintro ⟨result, out⟩ ⟨_, _, hLen, hWords⟩
  refine ⟨hLen.trans hlen, ?_⟩
  let f := fun i j => asCoefficient work.secret work.product
    (fun k => (FrodoSpec.aRow (bvals seed) i)[k]!) i j
  rw [packed_bytes_eq false 1344 8 f out (hLen.trans hlen)
    (fun i _ j _ => Nat.mod_lt _ (by decide)) (by simpa [f, Nat.mul_comm] using hWords)]
  apply congrArg (FrodoSpec.pack false)
  rw [mulAdd_matrix]
  apply matrix_congr
  intro i hi j hj
  change i < 1344 at hi
  change j < 8 at hj
  rw [matrix_get _ hi hj, gen_get _ i hi]
  change (_ + FrodoSpec.dotPrefix _ _ 1344) % FrodoSpec.q = _
  rw [Nat.add_comm]
  have h := dotPrefix_congr (fun k => (FrodoSpec.aRow (bvals seed) i)[k]!)
    (fun k => coefficient work.secret j k) (fun k => (FrodoSpec.aRow (bvals seed) i)[k]!)
    (fun k => ((FrodoSpec.transpose 8 1344 (matrixOf work.secret))[k]!)[j]!)
    1344 (fun _ _ => rfl) (fun k hk => by
      rw [FrodoSpec.transpose, matrix_get _ hk hj, matrixOf_get work.secret hj hk])
  rw [h]

theorem recover_product_matrix_spec (work : Workspace) (st ct : Slice U8) (message : Square)
    (hs : 21504 ≤ st.length) (hc : 21632 ≤ ct.length) :
    recover_product work st ct message ⦃ _ out =>
      matrixOf out = FrodoSpec.matrix 8 8 (fun i j =>
        let bp := FrodoSpec.unpack false 8 1344 ((bvals ct).take 21504)
        let c := FrodoSpec.unpack false 8 8 (((bvals ct).drop 21504).take 128)
        let s := FrodoSpec.unpack true 8 1344 (bvals st)
        ((c[i]!)[j]! + FrodoSpec.q - FrodoSpec.dot bp[i]! s[j]! % FrodoSpec.q) % FrodoSpec.q) ⦄ := by
  apply WP.spec_mono (recover_product_spec work st ct message hs hc)
  rintro ⟨out, m⟩ ⟨_, hMatrix⟩
  apply matrix_congr
  intro i hi j hj
  change i < 8 at hi
  change j < 8 at hj
  dsimp only
  rw [hMatrix i hi j hj, FrodoSpec.dot, unpack_part_get false 8 8 (bvals ct) 10752 i j hi hj]
  have h := dotPrefix_congr
    (fun k => FrodoSpec.wordAt false (bvals ct).toArray (1344*i+k))
    (fun k => FrodoSpec.wordAt true (bvals st).toArray (1344*j+k))
    (fun k => ((FrodoSpec.unpack false 8 1344 ((bvals ct).take 21504))[i]!)[k]!)
    (fun k => ((FrodoSpec.unpack true 8 1344 (bvals st))[j]!)[k]!)
    1344 (fun k hk => by
      rw [unpack_get _ _ _ _ _ _ hi hk, wordAt_take _ _ _ _ (by omega), Nat.mul_comm i 1344])
    (fun k hk => by rw [unpack_get _ _ _ _ _ _ hj hk, Nat.mul_comm j 1344])
  rw [h]
  rw [Nat.mul_comm i 8]
  rfl

end qum.frodokem
