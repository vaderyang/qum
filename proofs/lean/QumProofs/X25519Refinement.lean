import QumProofs.X25519Ladder
import QumProofs.X25519Scalar
import QumProofs.X25519Swap
open Aeneas Aeneas.Std Result

namespace qum.x25519

private instance : NeZero prime := ⟨by decide⟩

abbrev State (α : Type) := α × α × α × α × Bool

def roundF (x : F) (bit : Bool) (s : State F) : State F :=
  let (a,b,c,d,last) := s
  let (a',b',c',d') := dblAdd x (if last != bit then (c,d,a,b) else (a,b,c,d))
  (a',b',c',d',bit)

def values (s : State F) : State Nat := (s.1.val,s.2.1.val,s.2.2.1.val,s.2.2.2.1.val,s.2.2.2.2)

private def sqN (a : Nat) := a*a % prime
private def subN (a b : Nat) := (a+prime-b)%prime

private def dblN (x a b c d : Nat) (bit : Bool) : State Nat :=
  let t := (a+b)%prime
  let tt := sqN t
  let u := subN a b
  let uu := sqN u
  let e := subN tt uu
  let da := subN c d * t % prime
  let cb := ((c+d)%prime)*u % prime
  (tt*uu%prime, e*(tt+121665*e)%prime, sqN (da+cb), x*sqN (subN da cb)%prime,bit)

private def roundN (x : Nat) (bit : Bool) (s : State Nat) : State Nat :=
  let (a,b,c,d,last) := s
  if last != bit then dblN x c d a b bit else dblN x a b c d bit

private theorem subN_eq (a b : F) : subN a.val b.val = (a-b).val := by
  have h : b.val ≤ a.val+prime := by have := ZMod.val_lt b; omega
  rw [subN, ← ZMod.val_natCast, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]

private theorem dblN_eq (x a b c d : F) (bit : Bool) :
    dblN x.val a.val b.val c.val d.val bit =
    values (let (a',b',c',d') := dblAdd x (a,b,c,d); (a',b',c',d',bit)) := by
  have sq (v : F) : sqN v.val = (v^2).val := by rw [sqN, pow_two, ZMod.val_mul]
  have sumSq (v w : F) : sqN (v.val+w.val) = ((v+w)^2).val := by
    simp [sqN, pow_two, ZMod.val_mul, ZMod.val_add, Nat.mul_mod_mod, Nat.mod_mul_mod]
  have scale (v w : F) : v.val * (w.val+121665*v.val) % prime = (v*(w+121665*v)).val := by
    rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Nat.cast_ofNat]
  simp only [dblN, values, dblAdd, ← ZMod.val_add, subN_eq, sq, ← ZMod.val_mul, sumSq, scale]


private theorem roundN_eq (x : F) (bit : Bool) (s : State F) :
    roundN x.val bit (values s) = values (roundF x bit s) := by
  obtain ⟨a,b,c,d,last⟩ := s
  cases last <;> cases bit <;> apply dblN_eq

def finishF (s : State F) : List Nat :=
  let (a,b,c,d,sw) := s
  let (num,den) := if sw then (c,d) else (a,b)
  outputBytes (num * den ^ (prime-2)).val

private def finishN (s : State Nat) : List Nat :=
  let (a,b,c,d,sw) := s
  if sw then outputBytes (c*d.powMod (prime-2) prime%prime)
  else outputBytes (a*b.powMod (prime-2) prime%prime)

private theorem finishN_eq (s : State F) : finishN (values s) = finishF s := by
  obtain ⟨a,b,c,d,sw⟩ := s
  have eq (a b : F) : a.val*b.val.powMod (prime-2) prime % prime = (a*b^(prime-2)).val := by
    rw [Nat.powMod_def, Nat.mul_mod_mod, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  cases sw <;> simp [finishN, finishF, values, eq]

def ladder (x : F) (k : Nat) (remaining : Nat) (s : State F) :=
  (List.range' (255-remaining) remaining).foldl (fun st i => roundF x (k.testBit (254-i)) st) s

theorem rfc_ladder (scalar u : List Nat) :
    let x : F := RFC7748.decodeUCoordinate u
    RFC7748.x25519 scalar u = finishF (ladder x (RFC7748.decodeScalar25519 scalar) 255 (1,0,x,1,false)) := by
  let x := RFC7748.decodeUCoordinate u
  let k := RFC7748.decodeScalar25519 scalar
  let x' : F := x
  have hx : x'.val = x := by
    change (_ % prime) = _
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  let init : State F := (1,0,x',1,false)
  have init_eq : values init = (1,0,x,1,false) := by simp [values, init, hx, show (1:F).val = 1 from rfl]
  let body (i : Nat) (s : State Nat) : Id (ForInStep (State Nat)) :=
    let (a,b,c,d,last) := s
    let bit := k.testBit (254-i)
    if last != bit then pure (.yield (dblN x c d a b bit)) else pure (.yield (dblN x a b c d bit))
  have hb (i s) : body i s = pure (.yield (roundN x (k.testBit (254-i)) s)) := by
    simp only [body, roundN]; split <;> rfl
  change finishN (forIn [:255] (1,0,x,1,false) body : Id _) = _
  rw [show body = (fun i s => pure (.yield (roundN x (k.testBit (254-i)) s))) from funext₂ hb]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have e := List.foldl_hom values (g₂ := fun s i => roundN x (k.testBit (254-i)) s)
    (g₁ := fun s i => roundF x' (k.testBit (254-i)) s) (l := List.range' 0 255) (init := init)
    (by intro s i; rw [← hx]; exact roundN_eq _ _ _)
  rw [← init_eq]
  change finishN ((List.range' 0 255).foldl _ (values init)) = _
  rw [e, finishN_eq]
  rfl

private theorem ladder_succ (x : F) (k i : Nat) (hi : i < 255) (s : State F) :
    ladder x k (i+1) s = ladder x k i (roundF x (k.testBit i) s) := by
  simp only [ladder, List.range'_succ, List.foldl_cons,
    show 254-(255-(i+1)) = i by omega, show 255-(i+1)+1 = 255-i by omega]

def Represents (a b c d : Fe) (w : U8) (s : State F) : Prop :=
  Bounded a ∧ Bounded b ∧ Bounded c ∧ Bounded d ∧
  ∃ last, w = bitWord last ∧ (repr a, repr b, repr c, repr d, last) = s

private theorem word_xor (a b : Bool) : bitWord a ^^^ bitWord b = bitWord (a != b) := by
  cases a <;> cases b <;> rfl

private theorem word_val (b : Bool) : (bitWord b).val = b.toNat := by cases b <;> rfl

theorem ladder_loop_spec (k : Array U8 32#usize) (kn : Nat)
    (hk : ∀ t < 255, (leBytes (abytes k)).testBit t = kn.testBit t)
    (x a b c d : Fe) (sw : Bool) (i : Usize) (hi : i.val ≤ 255)
    (hx : Bounded x) (ha : Bounded a) (hb : Bounded b) (hc : Bounded c) (hd : Bounded d) :
    x25519_loop k x a b c d (bitWord sw) i ⦃ a' b' c' d' w =>
      Represents a' b' c' d' w (ladder (repr x) kn i.val (repr a,repr b,repr c,repr d,sw)) ⦄ := by
  unfold x25519_loop
  split
  · rename_i pos
    have hlen := k.property
    iterate 6 step
    let cur := kn.testBit i1.val
    have he : bit = bitWord cur := by
      apply UScalar.val_eq_imp
      rw [word_val, bit_post, UScalar.val_and, i5_post, i4_post]
      change ((i3.val >>> (i1.val%8)) &&& 1) = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have hb' : (leBytes (abytes k)).testBit i1.val = i3.val.testBit (i1.val%8) := by
        rw [le_bit _ _ (by scalar_tac), i3_post, getElem!_pos k.val (i1.val/8) (by scalar_tac)]
        simp only [i2_post]
      change _ = (kn.testBit i1.val).toNat
      rw [← hk i1.val (by scalar_tac), hb', Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : i3.val / 2^(i1.val%8) % 2 = 1 <;> simp [h]
      omega
    rw [he]
    simp only [lift, bind_ok, word_xor]
    step with cswap_spec a c (sw != cur) as ⟨a',c',h1⟩
    step with cswap_spec b d (sw != cur) as ⟨b',d',h2⟩
    have ei : i.val = i1.val+1 := by scalar_tac
    have ilt : i1.val < 255 := by omega
    rw [ei, ladder_succ (repr x) kn i1.val ilt]
    cases flag : sw != kn.testBit i1.val <;>
      simp only [flag, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl,rfl⟩ := h1 <;> obtain ⟨rfl,rfl⟩ := h2 <;>
      step with ladder_step_spec x a' b' c' d' hx (by assumption) (by assumption) (by assumption) (by assumption)
        as ⟨na,nb,nc,nd,ba,bb,bc,bd,hs⟩ <;>
      step with ladder_loop_spec k kn hk x na nb nc nd cur i1 (Nat.le_of_lt ilt) hx ba bb bc bd
        as ⟨_,_,_,_,_,hr⟩ <;>
      simpa only [roundF, flag, Bool.false_eq_true,
        ite_false, ite_true, ← hs] using hr
  · have eq : i.val = 0 := by scalar_tac
    simp only [WP.spec_ok, eq, ladder, List.range'_zero, List.foldl_nil]
    exact ⟨ha,hb,hc,hd,sw,rfl,rfl⟩
termination_by i.val
decreasing_by all_goals omega

/-- Total refinement for every pair of 32-byte strings, including u ≥ p and
    zero denominators. The fixed inversion chain computes the specified power at zero. -/
@[step] theorem x25519_spec (scalar u : Array U8 32#usize) :
    x25519 scalar u ⦃ out => abytes out = RFC7748.x25519 (abytes scalar) (abytes u) ⦄ := by
  let zero := Array.repeat 5#usize 0#u64
  have hz : Bounded zero := by dsimp [Bounded,limb,zero]; decide
  have ho : Bounded ONE := by unfold ONE Bounded limb; decide
  have vo : repr ONE = 1 := by unfold ONE; rfl
  have vz : repr zero = 0 := rfl
  unfold x25519
  rw [rfc_ladder]
  simp only [primitives.wipe_lanes, primitives.wipe32, bind_ok]
  step with clamp_spec scalar as ⟨k, hk⟩
  step with decode_spec u as ⟨x,hx,he⟩
  rw [← show bitWord false = 0#u8 from rfl]
  step with ladder_loop_spec k _ (fun t _ => congrArg (fun n : Nat => n.testBit t) hk) x ONE zero x ONE false 255#usize (by decide) hx ho hz hx ho
    as ⟨a,b,c,d,w,rel⟩
  obtain ⟨ha,hb,hc,hd,sw,rfl,hs⟩ := rel
  rw [vo,vz] at hs
  rw [← he, ← hs]
  step with cswap_spec a c sw as ⟨num,_,h1⟩
  step with cswap_spec b d sw as ⟨den,_,h2⟩
  cases sw <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at h1 h2 <;>
    obtain ⟨rfl,rfl⟩ := h1 <;> obtain ⟨rfl,rfl⟩ := h2 <;>
    step* <;> simp only [*, finishF, Bool.false_eq_true, ite_false, ite_true]

@[step] theorem x25519_base_spec (scalar : Array U8 32#usize) :
    x25519_base scalar ⦃ out => abytes out = RFC7748.x25519 (abytes scalar) Spec.x25519Base ⦄ := by
  unfold x25519_base
  step*
  rw [out_post, base1_post]
  rfl

end qum.x25519
