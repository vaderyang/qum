import Qum.Funs
import QumProofs.Rfc8439
open Aeneas Aeneas.Std Result

namespace RFC8439

theorem le_fromLEBytes (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toNat = le (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := b.isLt
    have hl := (BitVec.fromLEBytes l).isLt
    have hpow : 2^(8*(b::l).length) = 256*2^(8*l.length) := by
      rw [List.length_cons, Nat.mul_add, Nat.pow_add]; omega
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hpow, List.map_cons, le]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 256 * 2^(8*l.length)),
      Nat.mod_eq_of_lt (by omega : (BitVec.fromLEBytes l).toNat < 256 * 2^(8*l.length)),
      Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm _ (2^8), ← Nat.two_pow_add_eq_or_of_lt (i := 8) hb]
    rw [ih]; omega

end RFC8439
