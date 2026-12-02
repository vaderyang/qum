import QumProofs.KeccakSponge

open Aeneas Aeneas.Std Result

namespace qum.keccak

/-- The one-shot SHAKE128 interface used by ExpandA is the FIPS 202 sponge. -/
@[step] theorem shake128_spec (input out : Slice U8) :
    shake128 input out ⦃ result => result.length = out.length ∧
      bvals result = Fips202.shake128 (bvals input) out.length ⦄ := by
  exact sponge_spec input 168#usize 31#u8 out (by decide) (by decide)

end qum.keccak
