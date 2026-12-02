import QumProofs.RoundTrip
import QumProofs.MultiplyNtts
import QumProofs.PolyMul
open Aeneas Aeneas.Std Result

/-!
# End-to-end: the Rust code multiplies in R_q correctly

ML-KEM multiplies polynomials by transforming both factors with `ntt`,
multiplying pointwise with `multiply_ntts`, and transforming back with
`ntt_inv`. This file proves that this pipeline, as implemented in Rust
(src/ntt.rs), computes exactly the product in R_q = Z_q[X]/(X²⁵⁶ + 1).
-/

namespace qum.ntt

/-- **Polynomial multiplication.** For canonical inputs f and g, the Rust
    pipeline `ntt_inv(multiply_ntts(ntt f, ntt g))` succeeds, returns canonical
    coefficients, and equals the product f · g in R_q. -/
theorem rust_poly_mul_spec (f g : Array U16 256#usize) (hf : Wf f) (hg : Wf g) :
    (do
      let f' ← ntt f
      let g' ← ntt g
      let h' ← multiply_ntts f' g'
      ntt_inv h') ⦃ h =>
      Wf h ∧ toPoly h = Spec.polyMul (toPoly f) (toPoly g) ⦄ := by
  step with ntt_spec f hf as ⟨f', hf', hf''⟩
  step with ntt_spec g hg as ⟨g', hg', hg''⟩
  step with multiply_ntts_spec f' g' hf' hg' as ⟨h', hh', hh''⟩
  step with ntt_inv_spec h' hh' as ⟨h, hh, hh2⟩
  refine ⟨hh, ?_⟩
  rw [hh2, hh'', hf'', hg'', ← Spec.ntt_polyMul _ _ (toPoly_length f) (toPoly_length g),
    Spec.nttInv_ntt _ (Spec.polyMul_length _ _)]

end qum.ntt
