import QumProofs.MldsaKeyGen
import QumProofs.MldsaCommitment
import QumProofs.MldsaSample

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Coefficients Canonical toPoly)
open qum.mldsa.sampling (takeMapped matrixPrefix)

private abbrev Matrix := Array (Array Coefficients 7#usize) 8#usize
private abbrev Hints := Array (Array U8 256#usize) 8#usize

theorem usize_successor_decreases (i j : Usize) (h : j.val = i.val+1) :
    Usize.max - j.val < Usize.max - i.val := by scalar_tac

theorem poly_bound (a : Coefficients) (bound : Nat)
    (h : ∀ j < 256, (toPoly a)[j]! < bound) :
    ∀ x ∈ a.val, x.val < bound := by
  intro x hx
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hx
  have h' := h j (by simpa using hj)
  rw [arith.poly_get _ _ hj,he] at h'
  exact h'

theorem map₂_get (f : Nat → Nat → Nat) (a b : Fips204.Poly) (j : Nat) (hj : j < 256) :
    (Fips204.map₂ f a b)[j]! = f a[j]! b[j]! := by
  unfold Fips204.map₂
  rw [map_get _ _ _ (by simpa [Fips204.n] using hj), range_get Fips204.n j hj]

private theorem scale_t1 (ct : Coefficients) (j : Usize)
    (h : ∀ k < 256, j.val ≤ k → (toPoly ct)[k]! < 1024) :
    verify_commitment_loop0_loop0 ct j ⦃ out =>
      ∀ k < 256, (toPoly out)[k]! =
        if k < j.val then (toPoly ct)[k]! else (toPoly ct)[k]! * 8192 ⦄ := by
  unfold verify_commitment_loop0_loop0
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hj : j.val < 256 := by scalar_tac
    have hl : j.val < ct.val.length := by simpa using hj
    step as ⟨v,hv⟩
    have hs : v.val < 1024 := by
      have he := h j.val hj (by rfl)
      rwa [arith.poly_get _ _ hl,← hv] at he
    step as ⟨x,hX,_⟩
    have hValue : x.val = (toPoly ct)[j.val]! * 8192 := by
      rw [hX,Nat.shiftLeft_eq,arith.poly_get _ _ hl,← hv]
      exact Nat.mod_eq_of_lt (by simp [U32.size,U32.numBits,UScalarTy.numBits]; omega)
    step as ⟨a,hA⟩
    step as ⟨next,hNext⟩
    have h' : ∀ k < 256, next.val ≤ k → (toPoly a)[k]! < 1024 := by
      intro k hk hK
      rw [hA,arith.poly_set,_root_.Array.getElem!_set!_ne _ _ _ _ (by omega)]
      exact h _ hk (by omega)
    step with scale_t1 a next h' as ⟨out,hOut⟩
    rename_i k hk
    rw [hOut k hk,hA,arith.poly_set,hNext]
    by_cases he : k = j.val
    · subst k
      rw [_root_.Array.getElem!_set!_self _ _ _ (by simpa),hValue]
      simp
    · rw [_root_.Array.getElem!_set!_ne _ _ _ _ (Ne.symm he)]
      simp [show k < j.val+1 ↔ k < j.val by omega]
  · rename_i hge
    simp only [arith.N] at hge
    simp only [WP.spec_ok]
    intro k hk
    simp [show k < j.val by scalar_tac]
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

private theorem subtract_product (c w t : Coefficients) (j : Usize)
    (hc : Canonical c) (hw : Canonical w) (ht : Canonical t) :
    verify_commitment_loop0_loop1 c w t j ⦃ out => Canonical out ∧ ∀ k < 256,
      (toPoly out)[k]! = if k < j.val then (toPoly w)[k]! else
        Fips204.sub (toPoly w)[k]! (Fips204.mul (toPoly c)[k]! (toPoly t)[k]!) ⦄ := by
  unfold verify_commitment_loop0_loop1
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hj : j.val < 256 := by scalar_tac
    step as ⟨w0,hw0⟩
    step as ⟨t0,ht0⟩
    step as ⟨c0,hc0⟩
    have hW : w0.val < Fips204.q := by rw [hw0]; apply arith.canonical_get hw
    have hT : t0.val < Fips204.q := by rw [ht0]; apply arith.canonical_get ht
    have hC : c0.val < Fips204.q := by rw [hc0]; apply arith.canonical_get hc
    step with arith.mul_q_spec t0 c0 hT hC as ⟨y,hy,hY⟩
    step with arith.sub_q_spec w0 y hW hY as ⟨x,hx,hX⟩
    step as ⟨a,hA⟩
    step as ⟨next,hNext⟩
    have hCan : Canonical a := by rw [hA]; exact arith.canonical_set hw _ _ hX
    have hVal : x.val = Fips204.sub (toPoly w)[j.val]! (Fips204.mul (toPoly c)[j.val]! (toPoly t)[j.val]!) := by
      rw [hx,hy,arith.poly_get w j.val (by simpa using hj),arith.poly_get c j.val (by simpa using hj),
        arith.poly_get t j.val (by simpa using hj),← hw0,← ht0,← hc0]
      simp [Fips204.mul,Nat.mul_comm]
    step with subtract_product c a t next hc hCan ht as ⟨out,hOut,hVal'⟩
    refine ⟨hOut,?_⟩
    intro k hk
    rw [hVal' k hk,hA,arith.poly_set,hNext]
    by_cases he : k = j.val
    · subst k
      rw [_root_.Array.getElem!_set!_self _ _ _ (by simpa),hVal]
      simp
    · rw [_root_.Array.getElem!_set!_ne _ _ _ _ (Ne.symm he)]
      simp [show k < j.val+1 ↔ k < j.val by omega]
  · rename_i hge
    simp only [arith.N] at hge
    simp only [WP.spec_ok]
    exact ⟨hw, fun k hk => by simp [show k < j.val by scalar_tac]⟩
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

def hintsPoly (h : Hints) (j : Nat) : Fips204.Poly :=
  (abytes h.val[j]!).toArray

private theorem use_hints_row (g : U32) (h : Hints) (w1 : PolyVector) (w : Coefficients)
    (row j : Usize) (hr : row.val < 8) (hw : Canonical w)
    (hg : g = 95232#u32 ∨ g = 261888#u32) :
    verify_commitment_loop0_loop2 g h w1 w row j ⦃ out =>
      ∀ i < 8, ∀ k < 256, coeffAt out i k =
        if i = row.val ∧ j.val ≤ k then
          Fips204.useHint g.val (hintsPoly h i)[k]! (toPoly w)[k]!
        else coeffAt w1 i k ⦄ := by
  unfold verify_commitment_loop0_loop2
  split
  · rename_i hit
    simp only [arith.N] at hit
    have hj : j.val < 256 := by scalar_tac
    step as ⟨hRow,hRowEq⟩
    step as ⟨hint,hHint⟩
    step as ⟨x,hX⟩
    have hx : x.val < Fips204.q := by rw [hX]; apply arith.canonical_get hw
    step with arith.use_hint_spec hint x g hx hg as ⟨v,hV⟩
    step as ⟨r,put,hR,hPut⟩
    step as ⟨r1,hR1⟩
    step as ⟨next,hNext⟩
    have hPut' : put r1 = w1.set row (w1.val[row.val]!.set j v) := by
      rw [hPut,hR1,vector_value _ _ hr r hR]
    have hHint' : (hintsPoly h row.val)[j.val]! = hint.val := by
      have he : h.val[row.val]! = hRow := by
        rw [getElem!_pos h.val row.val (by simpa using hr), hRowEq]
      unfold hintsPoly
      rw [he,getElem!_pos (abytes hRow).toArray j.val (by simpa [abytes_length] using hj),
        List.getElem_toArray]
      simp only [abytes,List.getElem_map,hHint]
    have hResult : v.val = Fips204.useHint g.val (hintsPoly h row.val)[j.val]! (toPoly w)[j.val]! := by
      rw [hV,hHint',arith.poly_get w j.val (by simpa using hj),← hX]
    step with use_hints_row g h (put r1) w row next hr hw hg as ⟨out,hOut⟩
    rename_i i hi k hk
    rw [hOut i hi k hk,hPut',hNext,coeff_set _ _ _ _ _ _ hi hj]
    by_cases he : i = row.val
    · subst i
      by_cases hJ : k = j.val
      · subst k
        simp [hResult]
      · simp [hJ,show j.val+1 ≤ k ↔ j.val ≤ k by omega]
    · simp [he]
  · rename_i hit
    simp only [arith.N] at hit
    simp only [WP.spec_ok]
    intro i hi k hk
    simp [show ¬j.val ≤ k by scalar_tac]
termination_by Usize.max - j.val
decreasing_by scalar_decr_tac

private theorem decoded_t1_bound (bytes : List Nat) (i : Nat) (hi : i < 256) :
    (Fips204.simpleBitUnpack 10 bytes)[i]! < 1024 := by
  unfold Fips204.simpleBitUnpack
  rw [map_get _ _ _ (by simpa [Fips204.n] using hi)]
  exact Nat.mod_lt _ (by decide)

private theorem scaled_pk_spec (ct : Coefficients) (h : ∀ k < 256, (toPoly ct)[k]! < 1024) :
    verify_commitment_loop0_loop0 ct 0#usize ⦃ out => Canonical out ∧ toPoly out = (toPoly ct).map (·*8192) ⦄ := by
  step with scale_t1 ct 0#usize (fun k hk _ => h k hk) as ⟨out,hOut⟩
  have he : ∀ k < 256, (toPoly out)[k]! = (toPoly ct)[k]!*8192 := by
    intro k hk
    simpa using hOut k hk
  refine ⟨poly_bound _ _ (fun k hk => by rw [he k hk]; have := h k hk; simp [Fips204.q]; omega),?_⟩
  apply array_eq_at
  · simp
  · intro k hk
    have h' : k < 256 := by simpa using hk
    rw [map_get _ _ _ (by simpa using h'),he k h']

private theorem clear_product_spec (c w t : Coefficients) (hc : Canonical c) (hw : Canonical w) (ht : Canonical t) :
    verify_commitment_loop0_loop1 c w t 0#usize ⦃ out => Canonical out ∧ toPoly out =
      Fips204.map₂ Fips204.sub (toPoly w) (Fips204.product (toPoly c) (toPoly t)) ⦄ := by
  step with subtract_product c w t 0#usize hc hw ht as ⟨out,hCan,hOut⟩
  refine ⟨hCan,?_⟩
  apply array_eq_at
  · simp [Fips204.map₂,Fips204.n]
  · intro k hk
    have h : k < 256 := by simpa using hk
    rw [map₂_get _ _ _ _ h,Fips204.product,map₂_get _ _ _ _ h]
    simpa using hOut k h

private def decodedT1 (pk : List Nat) (i : Nat) : Fips204.Poly :=
  Fips204.simpleBitUnpack 10 (Fips204.block pk (32+320*i) 320)

def recoveredRow (pk : List Nat) (a : Matrix) (z : PolyVector) (cols g : Nat)
    (h : Hints) (c : Coefficients) (i j : Nat) : Nat :=
  let ct := Fips204.product (toPoly c) (Fips204.ntt ((decodedT1 pk i).map (·*8192)))
  let w := Fips204.nttInv (Fips204.map₂ Fips204.sub (productRow a cols z i) ct)
  Fips204.useHint g (hintsPoly h i)[j]! w[j]!

theorem verify_rows (rows cols : Usize) (g : U32) (pk : Slice U8) (z w1 : PolyVector)
    (h : Hints) (a : Matrix) (c w ct : Coefficients) (row : Usize)
    (hr : rows.val ≤ 8) (hc : cols.val ≤ 7) (hLen : pk.length = 32+320*rows.val)
    (hGamma : g = 95232#u32 ∨ g = 261888#u32) (hC : Canonical c)
    (hA : ∀ i < rows.val, ∀ j < cols.val, Canonical a.val[i]!.val[j]!)
    (hZ : ∀ j < cols.val, Canonical z.val[j]!) :
    verify_commitment_loop0 rows cols g pk z h a c w1 w ct row ⦃ out _ _ =>
      ∀ i < rows.val, ∀ j < 256, coeffAt out i j = if i < row.val then coeffAt w1 i j else
        recoveredRow (bvals pk) a z cols.val g.val h c i j ⦄ := by
  unfold verify_commitment_loop0
  split
  · rename_i hit
    have hRow : row.val < rows.val := hit
    have hR8 : row.val < 8 := by omega
    step as ⟨offset,hO⟩
    step as ⟨pos,hP⟩
    step as ⟨endPos,hEnd⟩
    step as ⟨packed,hPacked,hLen'⟩
    have hPk : bvals packed = Fips204.block (bvals pk) (32+320*row.val) 320 := by
      have hSize : endPos.val-pos.val = 320 := by scalar_tac
      have hStart : pos.val = 32+320*row.val := by scalar_tac
      simp only [bvals,hPacked,List.slice,List.map_take,List.map_drop,Fips204.block]
      rw [hSize,hStart]
    step with codec.simple_bit_unpack_spec packed 10#usize ct (by decide) (by scalar_tac)
      as ⟨t1,hT⟩
    have ht : ∀ i < 256, (toPoly t1)[i]! < 1024 := by
      intro i hi
      rw [hT]
      exact decoded_t1_bound _ i hi
    step with scaled_pk_spec t1 ht as ⟨scaled,hScaleCan,hScale⟩
    step with arith.ntt_spec scaled hScaleCan as ⟨tHat,hTHat,hTHat'⟩
    step as ⟨aRow,hARow⟩
    have ha : aRow = a.val[row.val]! := by
      rw [getElem!_pos a.val row.val (by simpa using hR8),hARow]
    step with matrix_product_row_spec aRow z cols w hc (by rw [ha]; exact hA _ hRow) hZ
      as ⟨az,hAz,hAZ⟩
    step with clear_product_spec c az tHat hC hAz hTHat as ⟨diff,hDiff,hDiff'⟩
    step with arith.ntt_inv_spec diff hDiff as ⟨adj,hAdj,hAdj'⟩
    step with use_hints_row g h w1 adj row 0#usize hR8 hAdj hGamma as ⟨mid,hM⟩
    step as ⟨next,hNext⟩
    step with verify_rows rows cols g pk z mid h a c adj tHat next hr hc hLen hGamma hC hA hZ
      as ⟨out,_,_,hOut⟩
    rename_i i hi j hj
    rw [hOut i hi j hj,hNext]
    by_cases he : i = row.val
    · subst i
      have hX : toPoly adj = Fips204.nttInv
          (Fips204.map₂ Fips204.sub (productRow a cols.val z row.val)
            (Fips204.product (toPoly c) (Fips204.ntt ((decodedT1 (bvals pk) row.val).map (·*8192))))) := by
        rw [hAdj',hDiff',hAZ,ha,hTHat',hScale,hT,hPk,decodedT1,productRow]
      simp [hM _ hR8 _ hj,hX,recoveredRow]
    · have hlt : i < row.val+1 ↔ i < row.val := by omega
      simp [hlt,hM i (by omega) j hj,he]
  · rename_i hstop
    simp only [WP.spec_ok]
    intro i hi j hj
    simp [show i < row.val by scalar_tac]
termination_by Usize.max - row.val
decreasing_by scalar_decr_tac

def recover (p : Fips204.Params) (pk : List Nat) (a : Fips204.Matrix)
    (zHat h : Fips204.Vector) (cHat : Fips204.Poly) : Fips204.Vector :=
  let t1 := (Fips204.pkDecode p pk).2
  let az := Fips204.matrixProduct a zHat
  let ct := t1.map (fun w => Fips204.product cHat (Fips204.ntt (w.map (· * 2^13))))
  (List.range p.k).toArray.map fun i =>
    Fips204.map₂ (Fips204.useHint p.gamma2) h[i]! (Fips204.nttInv (Fips204.map₂ Fips204.sub az[i]! ct[i]!))

/-- Equality of the recovered commitment for the decoded verification inputs. -/
def checkCommitment (p : Fips204.Params) (pk commitment mu : List Nat) (z h : Fips204.Vector) : Bool := Id.run do
  let rho := (Fips204.pkDecode p pk).1
  let some a := Fips204.expandA p rho | return false
  let some c := Fips204.sampleInBall p commitment | return false
  let w1 := recover p pk a (z.map Fips204.ntt) h (Fips204.ntt c)
  return commitment == Fips204.commitmentHash p mu w1

def hintsView (h : Hints) (rows : Nat) : Fips204.Vector :=
  (takeMapped (fun r => (abytes r).toArray) h rows).toArray

private theorem recovered_view (p : Fips204.Params) (pk : List Nat) (a : Matrix) (z out : PolyVector)
    (h : Hints) (c : Coefficients) (hk : p.k ≤ 8) (hl : p.l ≤ 7)
    (hOut : ∀ i < p.k, ∀ j < 256, coeffAt out i j = recoveredRow pk a z p.l p.gamma2 h c i j) :
    (takeMapped toPoly out p.k).toArray =
      recover p pk (matrixPrefix a p.l p.k).toArray (takeMapped toPoly z p.l).toArray
        (hintsView h p.k) (toPoly c) := by
  let az := Fips204.matrixProduct (matrixPrefix a p.l p.k).toArray (takeMapped toPoly z p.l).toArray
  let t1 := (Fips204.pkDecode p pk).2
  let ct := t1.map (fun w => Fips204.product (toPoly c) (Fips204.ntt (w.map (· * 2^13))))
  let f := fun (i : Nat) => Fips204.map₂ (Fips204.useHint p.gamma2) (hintsView h p.k)[i]!
    (Fips204.nttInv (Fips204.map₂ Fips204.sub az[i]! ct[i]!))
  change _ = (List.range p.k).toArray.map f
  rw [List.range_eq_range']
  apply vector_from_range out p.k 0 f hk
  intro i hi
  simp only [Nat.zero_add]
  apply array_eq_at
  · simp [f,Fips204.map₂,Fips204.n]
  · intro j hj
    have hJ : j < 256 := by simpa using hj
    change coeffAt out i j = (f i)[j]!
    rw [hOut i hi j hJ]
    unfold f
    rw [map₂_get _ _ _ _ hJ]
    have hT : t1[i]! = decodedT1 pk i := by
      unfold t1 Fips204.pkDecode
      rw [map_get _ _ _ (by simpa using hi),range_get _ _ hi]
      rfl
    have hCT : i < t1.size := by simpa [t1,Fips204.pkDecode] using hi
    have hHint : (hintsView h p.k)[i]! = hintsPoly h i :=
      vector_get _ h p.k i hi hk
    unfold recoveredRow
    rw [hHint,← productRow_eq _ _ _ _ _ hk hl hi, map_get _ t1 i hCT,hT]
    rfl

private theorem use_hint_bound (g h x : Nat) (hx : x < Fips204.q)
    (hg : g = 95232 ∨ g = 261888) :
    Fips204.useHint g h x < (Fips204.q-1)/(2*g) := by
  have hp : 0 < (Fips204.q-1)/(2*g) := by rcases hg with rfl|rfl <;> decide
  have hHigh := (arith.decompose_bounds x g hx hg).1
  unfold Fips204.useHint
  dsimp only
  split
  · exact hHigh
  · split <;> exact Nat.mod_lt _ hp

private theorem inverse_entry_bound (a : Fips204.Poly) (j : Nat) : (Fips204.nttInv a)[j]! < Fips204.q := by
  unfold Fips204.nttInv
  let transformed := [1,2,4,8,16,32,64,128].foldl (fun a len => Fips204.layer true len a) a
  change (transformed.map (Fips204.mul 8347681))[j]! < Fips204.q
  by_cases h : j < transformed.size
  · rw [map_get _ _ _ h]
    exact Nat.mod_lt _ (by decide)
  · rw [getElem!_neg _ _ (by simpa using h)]
    decide

private theorem recovered_bounds (p : Fips204.Params) (pk : List Nat) (a : Matrix) (z out : PolyVector)
    (h : Hints) (c : Coefficients)
    (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888) (hWidth : (Fips204.q-1)/(2*p.gamma2) ≤ 2^p.w1Width)
    (hOut : ∀ i < p.k, ∀ j < 256, coeffAt out i j = recoveredRow pk a z p.l p.gamma2 h c i j) :
    ∀ i < p.k, Canonical out.val[i]! ∧ ∀ x ∈ out.val[i]!.val, x.val < 2^p.w1Width := by
  intro i hi
  have hBound (j : Nat) (hj : j < 256) :
      (toPoly out.val[i]!)[j]! < (Fips204.q-1)/(2*p.gamma2) := by
    change coeffAt out i j < _
    rw [hOut i hi j hj,recoveredRow]
    exact use_hint_bound _ _ _ (inverse_entry_bound _ _) hg
  refine ⟨poly_bound _ _ (fun j hj => ?_),poly_bound _ _ (fun j hj => lt_of_lt_of_le (hBound j hj) hWidth)⟩
  have hQ : (Fips204.q-1)/(2*p.gamma2) ≤ Fips204.q := by rcases hg with h|h <;> rw [h] <;> decide
  exact lt_of_lt_of_le (hBound j hj) hQ

private theorem xor_zero (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have he := congrArg (fun a => a ^^^ y) h
    simpa [Nat.xor_assoc] using he
  · intro h; simp [h]

private theorem compare_loop (len : Usize) (commitment : Slice U8)
    (expected : Array U8 64#usize) (acc : U8) (i : Usize)
    (hl : len.val ≤ 64) (hc : commitment.length = len.val) :
    verify_commitment_loop1 len commitment expected acc i ⦃ result =>
      result.val = 0 ↔ acc.val = 0 ∧ ∀ j < len.val, i.val ≤ j →
        (abytes expected)[j]! = (bvals commitment)[j]! ⦄ := by
  unfold verify_commitment_loop1
  split
  · rename_i hit
    have hi : i.val < len.val := hit
    step as ⟨x,hx⟩
    step as ⟨y,hy⟩
    step as ⟨d,hd,_⟩
    step as ⟨a,ha,_⟩
    step as ⟨next,hNext⟩
    have hX : x.val = (abytes expected)[i.val]! := by
      rw [hx,abytes,getElem!_pos _ _ (by simp; omega),List.getElem_map]
    have hY : y.val = (bvals commitment)[i.val]! := by rw [hy,bvals_get]
    have hz : a.val = 0 ↔ acc.val = 0 ∧ x.val = y.val := by
      rw [ha,UScalar.val_or,Nat.or_eq_zero_iff,hd,UScalar.val_xor,xor_zero]
    step with compare_loop len commitment expected a next hl hc as ⟨out,hOut⟩
    rw [hOut,hz,hNext,hX,hY]
    constructor
    · rintro ⟨⟨ha',hx'⟩,hrest⟩
      refine ⟨ha', fun j hj hij => ?_⟩
      by_cases he : i.val = j
      · simpa [← he] using hx'
      · exact hrest _ hj (by omega)
    · rintro ⟨hZero,hAll⟩
      exact ⟨⟨hZero,hAll _ hi (by rfl)⟩,fun j hj hNext' => hAll j hj (by omega)⟩
  · rename_i hge
    simp only [WP.spec_ok]
    exact ⟨fun ha => ⟨ha,fun _ _ _ => by exfalso; scalar_tac⟩,And.left⟩
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

private theorem compare_spec (len : Usize) (commitment : Slice U8) (expected : Array U8 64#usize)
    (hl : len.val ≤ 64) (hc : commitment.length = len.val) :
    verify_commitment_loop1 len commitment expected 0#u8 0#usize ⦃ result =>
      result.val = 0 ↔ bvals commitment = (abytes expected).take len.val ⦄ := by
  step with compare_loop len commitment expected 0#u8 0#usize hl hc as ⟨out,hOut⟩
  rw [hOut]
  constructor
  · intro he
    apply List.ext_getElem (by simp [bvals_length,abytes_length,hc,Nat.min_eq_left hl])
    intro j h1 h2
    have hj : j < len.val := by simpa [bvals_length,hc] using h1
    have ha : j < (abytes expected).length := by simp [abytes_length]; omega
    rw [List.getElem_take,← getElem!_pos (bvals commitment) j h1,← getElem!_pos (abytes expected) j ha]
    exact (he.2 j hj (by simp)).symm
  · intro he
    refine ⟨trivial,?_⟩
    intro j hj _
    have ha : j < (abytes expected).length := by simp [abytes_length]; omega
    rw [he,getElem!_pos (abytes expected) j ha,
      getElem!_pos ((abytes expected).take len.val) j (by simp [abytes_length,Nat.min_eq_left hl,hj]),
      List.getElem_take]

/-- Recover and compare the encoded commitment of Algorithm 8. -/
theorem verify_commitment_spec (set : Fips204.ParameterSet) (p : Params) (hp : p.Matches set.params)
    (pk commitment : Slice U8) (mu : Array U8 64#usize) (z : PolyVector) (h : Hints)
    (hPk : pk.length = set.params.pkLen) (hCommit : commitment.length = set.params.cLen)
    (hz : ∀ i < set.params.l, Canonical z.val[i]!) :
    verify_commitment p pk commitment mu z h ⦃ valid _ =>
      valid = checkCommitment set.params (bvals pk) (bvals commitment) (abytes mu)
        (takeMapped toPoly z set.params.l).toArray (hintsView h set.params.k) ⦄ := by
  let ref := set.params
  have hk : ref.k ≤ 8 := by cases set <;> decide
  have hl : ref.l ≤ 7 := by cases set <;> decide
  have ht : ref.tau ≤ 64 := by cases set <;> decide
  have hg : ref.gamma2 = 95232 ∨ ref.gamma2 = 261888 := by cases set <;> decide
  have hW : 1 ≤ ref.w1Width ∧ ref.w1Width ≤ 20 := by cases set <;> decide
  have hRoom : 64+32*ref.w1Width*ref.k ≤ 1088 := by cases set <;> decide
  have hc : ref.cLen ≤ 64 := by cases set <;> decide
  have hWidth : (Fips204.q-1)/(2*ref.gamma2) ≤ 2^ref.w1Width := by cases set <;> decide
  have hK : p.k.val = ref.k := hp.1
  have hL : p.l.val = ref.l := hp.2.1
  have hT : p.tau.val = ref.tau := hp.2.2.2.1
  have hG : p.gamma2.val = ref.gamma2 := hp.2.2.2.2.2.1
  have hC : p.commitment_len.val = ref.cLen := hp.2.2.2.2.2.2.2.1
  have hGamma : p.gamma2 = 95232#u32 ∨ p.gamma2 = 261888#u32 := by rcases hg with h₁|h₂ <;> scalar_tac
  have hpMin : 32 ≤ pk.length := by rw [hPk,Fips204.Params.pkLen]; omega
  unfold verify_commitment
  step as ⟨rho,hRho,hRhoLen⟩
  have hRhoBytes : bvals rho = (Fips204.pkDecode ref (bvals pk)).1 := by
    simp [bvals,hRho,List.slice,List.map_take,Fips204.pkDecode]
  have hr : rho.length = 32 := by scalar_tac
  step with sampling.expand_a_spec p ref hp rho _ hr hk hl as ⟨okA,a,hA⟩
  cases okA
  · have hNone : Fips204.expandA ref (bvals rho) = none := by simpa using hA.symm
    rw [hRhoBytes] at hNone
    dsimp only [ref] at hNone
    simp [checkCommitment,hNone]
  · let refA := (matrixPrefix a ref.l ref.k).toArray
    have hSome : Fips204.expandA ref (bvals rho) = some refA := by
      simpa [hL,hK,refA] using hA.symm
    have ha : ∀ i < p.k.val, ∀ j < p.l.val, Canonical a.val[i]!.val[j]! := by
      simpa only [hK,hL] using sampled_matrix_canonical ref (bvals rho) a hk hl hSome
    rw [hRhoBytes] at hSome
    dsimp only [ref] at hSome
    simp only [↓reduceIte]
    step with sampling.sample_in_ball_spec ref p.tau commitment hT (by omega)
      as ⟨success,c,hSuccess,hBall⟩
    rcases hSuccess with rfl|rfl
    · have hNone : Fips204.sampleInBall ref (bvals commitment) = none := by simpa using hBall.symm
      simp only [↓reduceIte]
      step
      dsimp only [ref] at hNone
      simp [checkCommitment,hSome,hNone]
    · have hSomeC : Fips204.sampleInBall ref (bvals commitment) = some (toPoly c) := by simpa using hBall.symm
      have hCan : Canonical c := canonical_of_poly c (Fips204.sampleInBall_bound _ _ _ hSomeC)
      simp only [show ¬(1#u8) = 0#u8 by decide,↓reduceIte]
      step with arith.ntt_spec c hCan as ⟨cHat,hCanC,hCHat⟩
      step with ntt_vector_spec z p.l (by omega) (by simpa only [hL] using hz) as ⟨zHat,hZ⟩
      have hZHat : (takeMapped toPoly zHat ref.l).toArray = (takeMapped toPoly z ref.l).toArray.map Fips204.ntt := by
        exact vector_ntt_view _ _ ref.l (by omega) (fun i hi => (hZ i (by omega)).2)
      have hLen : pk.length = 32+320*p.k.val := by simp [hPk,hK,Fips204.Params.pkLen,ref,Nat.mul_comm]
      step with verify_rows p.k p.l p.gamma2 pk zHat _ h a cHat _ _ 0#usize
        (by omega) (by omega) hLen hGamma hCanC ha (fun i hi => (hZ i hi).1)
        as ⟨w1,w,ct,hOut⟩
      have hRows : ∀ i < ref.k, ∀ j < 256, coeffAt w1 i j =
          recoveredRow (bvals pk) a zHat ref.l ref.gamma2 h cHat i j := by
        simpa [hK,hL,hG] using hOut
      have hW1 := recovered_view ref (bvals pk) a zHat w1 h cHat hk hl hRows
      have hFit := recovered_bounds ref (bvals pk) a zHat w1 h cHat hg hWidth hRows
      step
      step
      step
      step with commitment_hash_spec p ref hp mu w1 _ hk hW hRoom hc hFit as ⟨expected,hExp⟩
      step
      step with compare_spec p.commitment_len commitment expected (by rw [hC]; exact hc)
        (by rw [hC]; exact hCommit)
        as ⟨mismatch,hMismatch⟩
      step
      step
      have he : (decide (mismatch = 0#u8)) =
          (bvals commitment == Fips204.commitmentHash ref (abytes mu) (takeMapped toPoly w1 ref.k).toArray) := by
        have hv : mismatch = 0#u8 ↔ mismatch.val = 0 := by scalar_tac
        have hf := hv.trans hMismatch
        rw [hC,hExp] at hf
        by_cases hEq : mismatch = 0#u8
        · simp [hEq,hf.mp hEq,ref]
        · have hn : ¬ bvals commitment =
                Fips204.commitmentHash ref (abytes mu) (takeMapped toPoly w1 ref.k).toArray :=
            fun x => hEq (hf.mpr x)
          simp [hEq,hn]
      rw [he,hW1,hZHat,hCHat]
      dsimp only [ref] at hSomeC
      simp [checkCommitment,hSome,hSomeC,refA,ref]

end qum.mldsa
