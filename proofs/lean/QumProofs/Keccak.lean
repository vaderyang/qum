import QumProofs.KeccakState
open Aeneas Aeneas.Std Result

namespace qum.keccak

private theorem ofFn_words {n : Usize} (a : Array U64 n) : ∃ f : Fin n.val → U64,
    a = Array.make n (List.ofFn f) := by
  have h : a.val.length = n.val := by simp
  refine ⟨fun i => a.val[i.val]'(by omega), (Array.eq_iff _ _).2 ?_⟩
  simp only [Array.make_val]
  apply List.ext_getElem
  · simp only [List.length_ofFn, h]
  · intro i h₁ h₂
    rw [List.getElem_ofFn]

private theorem index_make {α} [Inhabited α] {n : Usize} (l : List α) (hl) (i : Usize)
    (hi : i.val < n.val) :
    (Array.make n l hl).index_usize i = ok l[i.val]! := by
  have hb : i.val < l.length := by omega
  simp [Array.index_usize, List.getElem?_eq_getElem hb, getElem!_pos l i.val hb]

private theorem rot_zero (w : U64) :
    core.num.U64.rotate_left w 0#u32 = ⟨(Fips202.rot (word w) 0).toBitVec⟩ := by
  apply congrArg UScalar.mk
  change w.bv.rotateLeft 0 = (w.bv <<< (0 : Nat)) ||| (w.bv >>> (0 : Nat))
  simp [BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.ushiftRight_eq_zero]

/-- Express the two 5×5 loops as writes to a lane list. Removing bounds
    decisions here keeps the kernel computation on symbolic words small. -/
private def grid (init : Fips202.State) (ix : Nat → Nat → Nat) (v : Nat → Nat → UInt64) := Id.run do
  let mut b := init
  for y in [:5] do
    for x in [:5] do
      b := b.set! (ix x y) (v x y)
  return b

private def writeRow (ix : Nat → Nat → Nat) (v : Nat → Nat → UInt64) (l : List UInt64) (y : Nat) :=
  (List.range' 0 5).foldl (fun a x => a.set (ix x y) (v x y)) l

private theorem grid_list (l : List UInt64) (ix v) : grid l.toArray ix v =
    ((List.range' 0 5).foldl (writeRow ix v) l).toArray := by
  simp [grid]
  apply List.foldl_hom
  intro l y
  unfold writeRow
  apply List.foldl_hom
  intro a x
  simp

-- Evaluate only the public index schedule here. The lane values remain arbitrary.
private theorem rho_schedule (v : Nat → Nat → UInt64) :
    grid (_root_.Array.replicate 25 0) (fun x y => y+5*((2*x+3*y)%5)) v = #[
    v 0 0, v 1 1, v 2 2, v 3 3, v 4 4,
    v 3 0, v 4 1, v 0 2, v 1 3, v 2 4,
    v 1 0, v 2 1, v 3 2, v 4 3, v 0 4,
    v 4 0, v 0 1, v 1 2, v 2 3, v 3 4,
    v 2 0, v 3 1, v 4 2, v 0 3, v 1 4] := by
  rw [_root_.Array.replicate_eq_toArray_replicate, grid_list]
  unfold writeRow
  simp only [show List.range' 0 5 = [0,1,2,3,4] from rfl, List.foldl_cons, List.foldl_nil,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, List.replicate_succ, List.replicate_zero,
    List.set_cons_zero, List.set_cons_succ]

private theorem chi_schedule (f : Fin 25 → U64) (v : Nat → Nat → UInt64) :
    grid ((List.ofFn f).map word).toArray (fun x y => x+5*y) v = #[
    v 0 0, v 1 0, v 2 0, v 3 0, v 4 0,
    v 0 1, v 1 1, v 2 1, v 3 1, v 4 1,
    v 0 2, v 1 2, v 2 2, v 3 2, v 4 2,
    v 0 3, v 1 3, v 2 3, v 3 3, v 4 3,
    v 0 4, v 1 4, v 2 4, v 3 4, v 4 4] := by
  rw [grid_list]
  unfold writeRow
  simp only [show List.range' 0 5 = [0,1,2,3,4] from rfl, List.foldl_cons, List.foldl_nil,
    Nat.reduceAdd, Nat.reduceMul, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.set_cons_zero, List.set_cons_succ]

private def delta (a : Fips202.State) :=
  let c := (_root_.Array.range 5).map fun x =>
    Fips202.lane a x 0 ^^^ Fips202.lane a x 1 ^^^ Fips202.lane a x 2 ^^^
    Fips202.lane a x 3 ^^^ Fips202.lane a x 4
  (_root_.Array.range 5).map fun x => c[(x+4)%5]! ^^^ Fips202.rot c[(x+1)%5]! 1

private def shuffle (a d : Fips202.State) :=
  grid (_root_.Array.replicate 25 0) (fun x y => y + 5*((2*x+3*y)%5))
    (fun x y => Fips202.rot (Fips202.lane a x y ^^^ d[x]!) Fips202.offsets[x+5*y]!)

private def finish (b : Fips202.State) (rc : UInt64) :=
  let out := grid b (fun x y => x+5*y) (fun x y => Fips202.lane b x y ^^^
    ((~~~Fips202.lane b ((x+1)%5) y) &&& Fips202.lane b ((x+2)%5) y))
  out.set! 0 (out[0]! ^^^ rc)

private theorem round_stages (a : Fips202.State) (r : UInt64) :
    Fips202.round a r = finish (shuffle a (delta a)) r := rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem theta_spec (a : State) : theta a ⦃ out => lanes out = delta (lanes a) ⦄ := by
  obtain ⟨f, rfl⟩ := ofFn_words a
  simp (disch := decide) only [theta, index_make, lift, bind_ok, WP.spec_ok, lanes, Array.make_val]
  simp only [delta, show _root_.Array.range 5 = [0,1,2,3,4].toArray by decide,
    List.map_toArray, List.map_cons, List.map_nil]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem rho_pi_spec (a : State) (d : Array U64 5#usize) :
    rho_pi a d ⦃ out => lanes out = shuffle (lanes a) (lanes d) ⦄ := by
  obtain ⟨f, rfl⟩ := ofFn_words a
  obtain ⟨g, rfl⟩ := ofFn_words d
  simp (disch := decide) only [rho_pi, index_make, lift, bind_ok, WP.spec_ok, lanes,
    Array.make_val, rot_zero, shuffle, rho_schedule]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem chi_iota_spec (a : State) (rc : U64) :
    chi_iota a rc ⦃ out => lanes out = finish (lanes a) (word rc) ⦄ := by
  obtain ⟨f, rfl⟩ := ofFn_words a
  simp (disch := decide) only [chi_iota, chi, index_make, lift, bind_ok, WP.spec_ok, lanes,
    Array.make_val, finish, chi_schedule, _root_.Array.set!, List.setIfInBounds_toArray]
  rfl

@[step] theorem round_spec (a : State) (rc : U64) (d : Array U64 5#usize) (b : State) :
    round a rc d b ⦃ out _ _ => lanes out = Fips202.round (lanes a) (word rc) ⦄ := by
  unfold round
  step with theta_spec
  step with rho_pi_spec
  step with chi_iota_spec
  simp_all [round_stages]

theorem rc_spec : RC.val.map word = Fips202.rc.toList := by
  unfold RC Fips202.rc
  simp only [Array.make_val]
  rfl

private theorem permute_loop_spec (a : State) (d : Array U64 5#usize) (b : State) (r : Usize) :
    keccak_f1600_loop a d b r ⦃ out _ _ => lanes out =
      (RC.val.drop r.val).foldl (fun s k => Fips202.round s (word k)) (lanes a) ⦄ := by
  unfold keccak_f1600_loop
  split
  · rename_i hlt
    have h : r.val < RC.val.length := by rw [Array.length_eq]; scalar_tac
    step as ⟨rc, hrc⟩
    step with round_spec as ⟨a1, d1, b1, ha1⟩
    step as ⟨r1, hr1⟩
    step with permute_loop_spec a1 d1 b1 r1 as ⟨out, _, _, ho⟩
    rw [List.drop_eq_getElem_cons h, List.foldl_cons, ho, ha1, hrc, hr1]
  · simp [List.drop_of_length_le (show RC.val.length ≤ r.val by rw [Array.length_eq]; scalar_tac)]
termination_by 24-r.val
decreasing_by scalar_decr_tac

@[step] theorem keccak_f1600_spec (a : State) :
    keccak_f1600 a ⦃ out => lanes out = Fips202.keccakF1600 (lanes a) ⦄ := by
  unfold keccak_f1600
  step with permute_loop_spec a _ _ 0#usize as ⟨out, _, _, ho⟩
  simp only [primitives.wipe_lanes, bind_ok, WP.spec_ok]
  simpa [Fips202.keccakF1600, ← _root_.Array.foldl_toList, ← rc_spec, List.foldl_map] using ho

end qum.keccak
