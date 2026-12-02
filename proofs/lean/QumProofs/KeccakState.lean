import Qum.Funs
import QumProofs.Fips202
open Aeneas Aeneas.Std Result

namespace qum.keccak

abbrev State := Array U64 25#usize

def word (w : U64) : UInt64 := ⟨w.bv⟩

def lanes {n : Usize} (a : Array U64 n) : Fips202.State := (a.val.map word).toArray

theorem lane_get (a : State) (k : Nat) (h : k < a.val.length) :
    (lanes a)[k]! = word a.val[k] := by
  simp [lanes, List.getElem?_eq_getElem h]

theorem lanes_set (a : State) (k : Usize) (w : U64) :
    lanes (a.set k w) = (lanes a).set! k.val (word w) := by
  simp [lanes, Array.set_val_eq, List.map_set]

end qum.keccak
