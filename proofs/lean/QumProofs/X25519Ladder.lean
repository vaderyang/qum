import QumProofs.X25519Field
import QumProofs.X25519
open Aeneas Aeneas.Std Result

namespace qum.x25519

@[step] private theorem squares_loop_spec (n : Usize) (x : Fe) (i : Usize)
    (hx : Bounded x) (hi : i.val ≤ n.val) :
    squares_loop n x i ⦃ r => Bounded r ∧ repr r = repr x ^ (2^(n.val-i.val)) ⦄ := by
  unfold squares_loop
  split
  · rename_i hlt
    step*
    rw [r_post1, r1_post1, ← pow_mul, ← pow_succ',
      show n.val-i1.val+1 = n.val-i.val by scalar_tac]
    exact ⟨r_post,rfl⟩
  · simp [WP.spec_ok, show n.val-i.val = 0 by scalar_tac, hx]
termination_by n.val-i.val
decreasing_by scalar_decr_tac

@[step] private theorem extend_spec (x : Fe) (n : Usize) (y : Fe) (hx : Bounded x) (hy : Bounded y) :
    extend x n y ⦃ r => Bounded r ∧ repr r = repr x ^ (2^n.val) * repr y ⦄ := by
  unfold extend squares
  simp only [primitives.wipe_lanes, bind_ok]
  step*

@[step] theorem invert_spec (z : Fe) (hz : Bounded z) :
    invert z ⦃ r => Bounded r ∧ repr r = repr z ^ (prime-2) ⦄ := by
  unfold invert
  simp only [primitives.wipe_lanes, bind_ok]
  step*
  refine ⟨by assumption, ?_⟩
  simp only [*, ← pow_mul, ← pow_add, ← pow_succ]
  rfl

abbrev Coords (α : Type) := α × α × α × α
def dblAdd (x : F) (s : Coords F) : Coords F :=
  let (x2,z2,x3,z3) := s
  let a := x2+z2
  let b := x2-z2
  let aa := a^2
  let bb := b^2
  let e := aa-bb
  let da := (x3-z3)*a
  let cb := (x3+z3)*b
  (aa*bb, e*(aa+121665*e), (da+cb)^2, x*(da-cb)^2)

@[step] theorem ladder_step_spec (x x2 z2 x3 z3 : Fe) (hx : Bounded x)
    (hx2 : Bounded x2) (hz2 : Bounded z2) (hx3 : Bounded x3) (hz3 : Bounded z3) :
    ladder_step x x2 z2 x3 z3 ⦃ a b c d =>
      Bounded a ∧ Bounded b ∧ Bounded c ∧ Bounded d ∧
      (repr a,repr b,repr c,repr d) = dblAdd (repr x) (repr x2,repr z2,repr x3,repr z3) ⦄ := by
  let scale := Array.make 5#usize [121665#u64,0#u64,0#u64,0#u64,0#u64]
  have hb : Bounded scale := by dsimp [Bounded, limb, scale]; decide
  have hs : repr scale = 121665 := rfl
  unfold ladder_step
  simp only [show Array.make 5#usize [121665#u64,0#u64,0#u64,0#u64,0#u64] = scale from rfl]
  simp only [primitives.wipe_lanes, bind_ok]
  step*
  refine ⟨by assumption, by assumption, by assumption, by assumption, ?_⟩
  simp only [*, dblAdd]
  rw [mul_comm _ (121665 : F)]

end qum.x25519
