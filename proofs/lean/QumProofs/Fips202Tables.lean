import QumProofs.Fips202

namespace Fips202

/-- Walk the 24 non-origin lanes in Algorithm 2. -/
private def rhoWalk : Nat → Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, _, a => a
  | n+1, t, x, y, a => rhoWalk n (t+1) y ((2*x+3*y)%5)
      (a.set! (x+5*y) (((t+1)*(t+2)/2)%64))

theorem offsets_algorithm2 : offsets = rhoWalk 24 0 1 0 (Array.replicate 25 0) := by
  decide +kernel

/-- The destination of our scatter is exactly the source relation of Algorithm 3. -/
theorem pi_algorithm3 : ∀ x y : Fin 5,
    let u := y.val
    let v := (2*x.val + 3*y.val)%5
    (u+3*v)%5 = x.val ∧ u = y.val := by decide +kernel

/-- One clock of Algorithm 5, with R[0] stored in the least significant bit. -/
private def clock (r : UInt8) : UInt8 :=
  (r <<< 1) ^^^ (if r &&& 0x80 = 0 then 0 else 0x71)

/-- Algorithm 6 takes seven consecutive low bits; bit j goes to position 2^j−1. -/
private def nextRC (r : UInt8) : UInt8 × UInt64 :=
  (List.range 7).foldl (fun (r, w) j =>
    (clock r, w ||| ((r &&& 1).toUInt64 <<< (2^j-1 : Nat).toUInt64))) (r, 0)

theorem rc_algorithms5_6 : rc =
    ((List.range 24).foldl (fun (r, table) _ =>
      let (s, w) := nextRC r
      (s, table.push w)) (1, (#[] : Array UInt64))).2 := by
  decide +kernel

/-- For a reduced offset the two UInt64 shifts implement the cyclic rotation
    of a 64-bit lane, including the zero offset at (0,0). -/
theorem rot_lane (w : UInt64) (offset : Fin 64) :
    (rot w offset).toBitVec = w.toBitVec.rotateLeft offset := by
  have h := offset.isLt
  by_cases hz : offset.val = 0
  · simp [rot, hz, BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.ushiftRight_eq_zero]
  · change (w.toBitVec <<< (offset.val % (2^64) % 64)) |||
        (w.toBitVec >>> ((64-offset.val)%64 % (2^64) % 64)) = _
    rw [Nat.mod_eq_of_lt (show offset.val < 2^64 by omega), Nat.mod_eq_of_lt h]
    have hsub : 64-offset.val < 64 := by omega
    simp [BitVec.rotateLeft, BitVec.rotateLeftAux, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hsub,
      Nat.mod_eq_of_lt (show 64-offset.val < 2^64 by omega)]

end Fips202
