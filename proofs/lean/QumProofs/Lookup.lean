import QumProofs.Envelope

open Aeneas Aeneas.Std Result

namespace qum.envelope

private theorem selected_byte (old new : U8) (yes : Bool) :
    old ^^^ ((new ^^^ old) &&& (if yes then 255#u8 else 0#u8)) =
      if yes then new else old := by
  cases yes <;> apply congrArg UScalar.mk <;> simp
  rw [BitVec.xor_comm new.bv old.bv]
  simp [← BitVec.xor_assoc]

private theorem select_loop_spec (selected candidate : Array U8 32#usize) (take : Bool) (j : Usize) :
    select_key_loop selected candidate (if take then 255#u8 else 0#u8) j ⦃ result =>
      ∀ k < 32, result.val[k]! = if take ∧ j.val ≤ k then candidate.val[k]! else selected.val[k]! ⦄ := by
  unfold select_key_loop
  split
  · step*
    rw [result_post k k_post, j1_post, a_post]
    have hk : k < selected.val.length := by simpa using k_post
    rw [Array.set_val_eq, getElem!_pos (selected.val.set j.val i4) k (by simpa using hk)]
    by_cases he : k = j.val
    · subst k
      simp only [Nat.not_succ_le_self, and_false, ite_false, List.getElem_set_self, le_refl, and_true]
      rw [getElem!_pos candidate.val j.val (by simpa using hk),getElem!_pos selected.val j.val hk,
          ← i_post, ← i1_post]
      have hbits : i4 = i1 ^^^ ((i ^^^ i1) &&& (if take then 255#u8 else 0#u8)) := by
        apply congrArg UScalar.mk
        rw [i4_post1,i3_post1,i2_post1]
        rfl
      exact hbits.trans (selected_byte i1 i take)
    · have hj : j.val + 1 ≤ k ↔ j.val ≤ k := by omega
      simp only [hj,List.getElem_set_ne (Ne.symm he),getElem!_pos selected.val k hk]
  · simp only [WP.spec_ok]
    intro k hk
    rw [ite_eq_right (by scalar_tac)]
termination_by 32-j.val
decreasing_by scalar_decr_tac

/-- A successful private tag selects all 32 candidate bytes. A failure preserves the previous key. -/
theorem select_key_spec (old candidate : Array U8 32#usize) (take : Bool) :
    select_key old candidate (if take then 255#u8 else 0#u8) ⦃ out =>
      out = if take then candidate else old ⦄ := by
  unfold select_key
  step with select_loop_spec old candidate take 0#usize as ⟨out,ho⟩
  apply (Array.eq_iff ..).mpr
  apply List.ext_getElem (by cases take <;> simp)
  intro j hj ht
  rw [← getElem!_pos _ j hj, ← getElem!_pos _ j ht,ho j (by simpa using hj)]
  cases take <;> simp

end qum.envelope

namespace qum.envelope

/-- A counted scan of a public number of stanzas; the actual private primitive result
    changes the accumulator handed to the next iteration. -/
def walk (sk : keys.wire.SecretKey) (header : Slice U8) (shape : Layout)
    (alg : keys.wire.Algorithm) : Nat → Usize → Selection → Result Selection
  | 0, _, acc => ok acc
  | n+1, i, acc => do
    let next ← scan_stanza acc sk header shape i alg
    let j ← i + 1#usize
    walk sk header shape alg n j next

private theorem loop_eq_walk (sk : keys.wire.SecretKey) (header : Slice U8) (shape : Layout)
    (alg : keys.wire.Algorithm) (n : Nat) (i : Usize) (acc : Selection)
    (h : i.val+n = shape.stanzas.val.length) :
    scan_loop sk header shape acc alg i = walk sk header shape alg n i acc := by
  induction n generalizing i acc with
  | zero =>
    rw [scan_loop,ite_eq_right (by scalar_tac : ¬i < alloc.vec.Vec.len shape.stanzas)]
    rfl
  | succ n ih =>
    rw [scan_loop,ite_eq_left (by scalar_tac : i < alloc.vec.Vec.len shape.stanzas),walk]
    congr 1
    funext next
    have valid : UScalar.check_bounds .Usize (i.val+1) := by
      apply (UScalar.check_bounds_eq_inBounds ..).mpr
      have hb := shape.stanzas.property
      scalar_tac
    have inc : i + 1#usize = ok (UScalar.ofNatCore (i.val+1) (UScalar.check_bounds_imp_inBounds valid)) := by
      change UScalar.tryMk .Usize (i.val+1) = _
      simp only [UScalar.tryMk,UScalar.tryMkOpt,valid,↓reduceDIte,Result.ofOption]
    rw [inc]
    simp only [bind_ok]
    apply ih
    change i.val+1+n = _
    omega

/-- All parsed indices are visited once in ascending order, independently of
    previous match masks. Primitive failure or divergence propagates through Result. -/
theorem scan_public_schedule (sk : keys.wire.SecretKey) (header : Slice U8) (shape : Layout) :
    scan sk header shape = walk sk header shape sk.public.alg shape.stanzas.val.length
      0#usize ⟨Array.repeat 32#usize 0#u8,0#u8,0#u8⟩ := by
  unfold scan keys.wire.SecretKey.public_key keys.wire.PublicKey.algorithm
  simp only [bind_ok]
  apply loop_eq_walk
  simp

end qum.envelope
