import QumProofs.X25519Field
open Aeneas Aeneas.Std Result

namespace qum.x25519

private def mask (bit : Bool) : U64 := if bit then 18446744073709551615#u64 else 0#u64

private theorem exchange (a b : U64) (bit : Bool) :
    let d := mask bit &&& (a ^^^ b)
    (a ^^^ d, b ^^^ d) = if bit then (b,a) else (a,b) := by
  cases bit <;> apply Prod.ext <;> apply congrArg UScalar.mk <;>
    simp [mask]
  · simp [← BitVec.xor_assoc]
  · rw [BitVec.xor_comm a.bv b.bv]
    simp [← BitVec.xor_assoc]

private theorem loop_spec (a b : Fe) (bit : Bool) (i : Usize) :
    cswap_loop a b (mask bit) i ⦃ x y => ∀ j < 5,
      (x.val[j]!, y.val[j]!) =
      if i.val ≤ j ∧ bit then (b.val[j]!,a.val[j]!) else (a.val[j]!,b.val[j]!) ⦄ := by
  unfold cswap_loop
  split
  · rename_i hi
    step*
    rw [x_post j j_post, i6_post, a1_post, a2_post]
    have aj : j < a.val.length := by simpa using j_post
    have bj : j < b.val.length := by simpa using j_post
    simp only [Array.set_val_eq, getElem!_pos (a.val.set i.val i4) j (by simpa using aj),
      getElem!_pos (b.val.set i.val i5) j (by simpa using bj)]
    by_cases h : j = i.val
    · subst j
      simp only [Nat.not_succ_le_self, false_and, ite_false, List.getElem_set_self,
        le_refl, true_and, getElem!_pos a.val i.val aj, getElem!_pos b.val i.val bj, ← i1_post, ← i2_post]
      have e4 : i4 = i1 ^^^ (mask bit &&& (i1 ^^^ i2)) := congrArg UScalar.mk (by
        rw [i4_post1, delta_post1, i3_post1]; rfl)
      have e5 : i5 = i2 ^^^ (mask bit &&& (i1 ^^^ i2)) := congrArg UScalar.mk (by
        rw [i5_post1, delta_post1, i3_post1]; rfl)
      rw [e4,e5]
      exact exchange _ _ _
    · have iff : i.val + 1 ≤ j ↔ i.val ≤ j := by omega
      simp [List.getElem_set_ne (Ne.symm h), iff, getElem!_pos a.val j aj, getElem!_pos b.val j bj]
  · simp only [WP.spec_ok]
    intro j hj
    simp [show ¬ i.val ≤ j by scalar_tac]
termination_by 5-i.val
decreasing_by scalar_decr_tac

def bitWord (b : Bool) : U8 := if b then 1#u8 else 0#u8

private theorem fe_ext {a b : Fe} (h : ∀ j < 5, a.val[j]! = b.val[j]!) : a = b := by
  apply (Array.eq_iff ..).mpr
  apply List.ext_getElem (by simp)
  intro j ha hb
  simpa only [getElem!_pos a.val j ha, getElem!_pos b.val j hb] using h j (by simpa using ha)

@[step] theorem cswap_spec (a b : Fe) (bit : Bool) :
    cswap a b (bitWord bit) ⦃ x y => (x,y) = if bit then (b,a) else (a,b) ⦄ := by
  have eq : cswap a b (bitWord bit) = cswap_loop a b (mask bit) 0#usize := by
    simp only [cswap, lift, bind_ok]
    congr 1
    cases bit <;> rfl
  rw [eq]
  step with loop_spec a b bit 0#usize as ⟨x,y,h⟩
  cases bit <;> simp only [Nat.zero_le, true_and, Bool.false_eq_true, ite_false, ite_true] at *
  all_goals apply Prod.ext <;> apply fe_ext <;> intro j hj
  all_goals first | exact congrArg Prod.fst (h j hj) | exact congrArg Prod.snd (h j hj)

end qum.x25519
