import QumProofs.NttInv
import QumProofs.Inverse
open Aeneas Aeneas.Std Result

/-!
# End-to-end: `ntt_inv(ntt(f)) = f` for the Rust code

Combines the refinement theorems for the Rust `ntt` / `ntt_inv` (src/ntt.rs)
with the mathematical theorem `Spec.nttInv_ntt`.
-/

namespace qum.ntt

theorem toPoly_length (f : Array U16 256#usize) : (toPoly f).length = 256 := by
  simp [toPoly, length_val]

/-- On canonical arrays, `toPoly` loses no information. -/
theorem toPoly_inj {f g : Array U16 256#usize} (hf : Wf f) (hg : Wf g)
    (h : toPoly f = toPoly g) : f = g := by
  apply Aeneas.Std.Array.ext f g
  apply List.ext_getElem (by rw [length_val, length_val])
  intro n h1 h2
  have e := congrArg (·[n]!) h
  rw [toPoly_get f n h1, toPoly_get g n h2] at e
  have hf' := Wf_get hf n h1
  have hg' := Wf_get hg n h2
  apply UScalar.eq_of_val_eq
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hf', Nat.mod_eq_of_lt hg'] at this

/-- **Round trip.** For every array of canonical coefficients, running the Rust
    `ntt` and then the Rust `ntt_inv` succeeds and returns exactly the input. -/
theorem ntt_inv_ntt_spec (f : Array U16 256#usize) (hf : Wf f) :
    (do let g ← ntt f; ntt_inv g) ⦃ h => h = f ⦄ := by
  step with ntt_spec f hf as ⟨g, hg, hg'⟩
  step with ntt_inv_spec g hg as ⟨h, hh, hh'⟩
  apply toPoly_inj hh hf
  rw [hh', hg', Spec.nttInv_ntt _ (toPoly_length f)]

end qum.ntt
