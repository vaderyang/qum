import QumProofs.Fips202
import QumProofs.X25519
import QumProofs.XWingSpec

/-! Concrete primitives for executing the parameterized KEM specs. -/
namespace Spec.Exec

/-- Switching the §7.2 guard from classical choice to the bounded decision
    preserves its value for every key, including malformed inputs. -/
theorem decideEkValidFor_eq_classical (p : ParameterSet) (ek : List Nat) :
    decideEkValidFor p ek = Classical.propDecidable (ekValidFor p ek) := Subsingleton.elim _ _

theorem decideEkValid_eq_classical (ek : List Nat) :
    decideEkValid ek = Classical.propDecidable (ekValid ek) :=
  decideEkValidFor_eq_classical .mlkem768 ek

/-- FIPS 203 Algorithm 7. Each SHAKE128 rate block has 56 complete triples.
    Keep the accepted prefix across squeezes and stop only when it is full.
    As in the standard, the number of squeezes has no fixed upper bound. -/
def sampleBlocks (state : Fips202.State) (accepted : List Nat) : List Nat :=
  let block := Fips202.rateBytes state 168
  let next := (triples block).foldl sampleStep accepted
  if next.length = 256 then next else sampleBlocks (Fips202.keccakF1600 state) next
partial_fixpoint

def prims : Prims where
  H := Fips202.sha3_256
  G s := (Fips202.sha3_512 s).splitAt 32
  J s := Fips202.shake256 s 32
  PRF s b := Fips202.shake256 (s ++ [b]) 128
  SampleNTT s := (sampleBlocks (Fips202.absorb 168 0x1f s) []).map (fun x => (x : Zq))

def xPrims : XPrims where
  SHAKE96 s := Fips202.shake256 s 96
  X25519 := RFC7748.x25519

end Spec.Exec
