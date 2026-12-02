import QumProofs.X25519Field
import QumProofs.X25519
import QumProofs.XWing
open Aeneas Aeneas.Std Result

namespace qum.x25519

def pack (w : Nat) (l : List Nat) := l.foldr (fun a s => a + 2^w * s) 0
def leBytes (b : List Nat) := pack 8 b

private theorem pack_bit (w : Nat) (hw : 0 < w) (l : List Nat)
    (hl : ∀ a ∈ l, a < 2^w) (i : Nat) :
    (pack w l).testBit i = l[i/w]!.testBit (i%w) := by
  induction l generalizing i with
  | nil => simp [pack]
  | cons b bs ih =>
    change (b + 2^w * pack w bs).testBit i = _
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (hl b (by simp))]
    split
    · rename_i h
      simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · rename_i h
      rw [ih (by intro a ha; exact hl a (by simp [ha]))]
      have eq : i / w = (i-w)/w + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel (show w ≤ i by omega)]
        rw [Nat.add_div_right _ hw]
      have em : (i-w)%w = i%w := by
        conv_rhs => rw [← Nat.sub_add_cancel (show w ≤ i by omega)]
        simp
      simp [eq, em]

theorem le_bit (k : Array U8 32#usize) (i : Nat) (hi : i < 256) :
    (leBytes (abytes k)).testBit i = k.val[i/8]!.val.testBit (i%8) := by
  have h : i/8 < k.val.length := by simp; omega
  rw [leBytes, pack_bit 8 (by decide) _ (by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact b.hBounds)]
  simp [abytes, List.getElem?_eq_getElem h]

-- A prefix of the source bit string has been copied into little-endian digits.
def PrefixBits {ty n} (a : Array (UScalar ty) n) (w done : Nat) (source : Nat → Bool) : Prop :=
  ∀ k < n.val, ∀ j, a.val[k]!.val.testBit j =
    (decide (j < w ∧ k*w+j < done) && source (k*w+j))

private theorem prefix_set {ty n} (a : Array (UScalar ty) n) (w done : Nat)
    (src : Nat → Bool) (h : PrefixBits a w done src) (hw : 0 < w)
    (k : Usize) (hk : k.val = done/w) (val : UScalar ty)
    (hv : ∀ j, val.val.testBit j =
      (a.val[k.val]!.val.testBit j || (decide (j = done%w) && src done))) :
    PrefixBits (a.set k val) w (done+1) src := by
  intro m hm j
  have hm' : m < a.val.length := by simpa using hm
  have hdiv := Nat.div_add_mod done w
  rw [Array.set_val_eq, getElem!_pos _ _ (by simpa using hm')]
  by_cases eq : m = k.val
  · subst m
    rw [List.getElem_set_self, hv, h _ hm j, hk]
    have rel : done / w * w + done%w = done := by simpa [Nat.mul_comm] using hdiv
    have modlt := Nat.mod_lt done hw
    by_cases hj : j = done%w
    · subst j; simp [rel, modlt]
    · have iff : done/w*w+j < done+1 ↔ done/w*w+j < done := by omega
      simp [hj, iff]
  · rw [List.getElem_set_ne (by omega), ← getElem!_pos _ m hm', h _ hm j]
    by_cases hj : j < w
    · have ne : m*w+j ≠ done := by
        intro he
        have : (m*w+j)/w = m := by simp [Nat.add_comm (m*w), Nat.add_mul_div_right,
          Nat.div_eq_of_lt hj, hw]
        rw [he, ← hk] at this
        exact eq this.symm
      have iff : m*w+j < done+1 ↔ m*w+j < done := by omega
      simp [iff]
    · simp [hj]

private theorem prefix_zero {ty : UScalarTy} (n : Usize) (w : Nat) (src : Nat → Bool) :
    PrefixBits (Array.repeat n (@UScalar.zero ty)) w 0 src := by
  intro k hk j
  simp [Array.repeat, hk, UScalar.zero]

private theorem shifted_bit (v s j width : Nat) (src : Bool) (hs : s < width)
    (hv : v = src.toNat) :
    (((v <<< s) % 2^width).testBit j) = (decide (j = s) && src) := by
  subst v
  cases src <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
  by_cases eq : j = s <;> simp_all [eq_comm]

private theorem low_bit (v i : Nat) : ((v >>> i) &&& 1) = (v.testBit i).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : v / 2^i % 2 = 1 <;> simp [h]
  omega

private theorem decode_loop_spec (u : Array U8 32#usize) (x : Fe) (i : Usize)
    (hi : i.val ≤ 255) (hp : PrefixBits x 51 i.val (leBytes (abytes u)).testBit) :
    decode_loop u x i ⦃ r => PrefixBits r 51 255 (leBytes (abytes u)).testBit ⦄ := by
  unfold decode_loop
  split
  · rename_i lt
    have h8 : i.val/8 < u.val.length := by simp; scalar_tac
    have h51 : i.val/51 < x.val.length := by simp; scalar_tac
    step*
    case hp =>
      rw [a_post, i11_post]
      apply prefix_set _ _ _ _ hp (by decide) _ i8_post
      intro j
      rw [i10_post, UScalar.val_or, Nat.testBit_or, getElem!_pos _ _ (by omega), ← i9_post,
        i7_post, i6_post, le_bit _ _ (by omega)]
      congr 1
      simp only [U64.size, U64.numBits, UScalarTy.numBits]
      apply shifted_bit i5.val (i.val%51) j 64 _ (by omega)
      rw [i5_post, U8.cast_U64_val_eq, bit_post, UScalar.val_and, i4_post, i3_post]
      change ((i2.val >>> (i.val%8)) &&& 1) = _
      rw [low_bit, i2_post, getElem!_pos u.val _ h8]
      simp only [i1_post]
  · simp only [WP.spec_ok]
    simpa [show i.val = 255 by scalar_tac] using hp
termination_by 255-i.val
decreasing_by scalar_decr_tac

def Tight (x : Fe) : Prop := ∀ i < 5, limb x i < radix

private theorem tight_integer {x : Fe} (hx : Tight x) : integer x < 2^255 := by
  have := hx 0 (by decide); have := hx 1 (by decide); have := hx 2 (by decide)
  have := hx 3 (by decide); have := hx 4 (by decide)
  dsimp [integer, wide, radix] at *; omega

private theorem limb_bit (x : Fe) (hx : Tight x) (i : Nat) (hi : i < 255) :
    (integer x).testBit i = (limb x (i/51)).testBit (i%51) := by
  let l := List.ofFn (fun k : Fin 5 => limb x k)
  have eq : integer x = pack 51 l := by simp [l, pack, integer, wide, List.ofFn_succ, radix]
  rw [eq,pack_bit 51 (by decide) _ (by
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    exact hx k k.isLt)]
  rw [getElem!_pos l _ (by simp [l]; omega)]
  exact congrArg (fun n : Nat => n.testBit (i%51)) (List.getElem_ofFn ..)

@[step] theorem decode_spec (u : Array U8 32#usize) :
    decode u ⦃ x => Bounded x ∧ repr x = (RFC7748.decodeUCoordinate (abytes u) : F) ⦄ := by
  unfold decode
  step with decode_loop_spec u _ 0#usize (by decide) (prefix_zero _ _ _) as ⟨x, h⟩
  have tight : Tight x := by
    intro k hk
    by_contra! hn
    obtain ⟨j,hj,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n := 51) hn
    have eq := h k hk j
    simp [limb, show ¬ j < 51 by omega] at hb eq
    simp_all [limb]
  have eq : integer x = leBytes (abytes u) % 2^255 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 255
    · rw [limb_bit x tight i hi, limb, h (i/51) (by change i/51 < 5; omega) (i%51)]
      simp [show i/51*51+i%51 = i by omega, hi, Nat.mod_lt _ (by decide : 0 < 51)]
    · simp [hi, Nat.testBit_eq_false_of_lt ((tight_integer tight).trans_le (Nat.pow_le_pow_right
        (by decide) (by omega : 255 ≤ i)))]
  constructor
  · exact ⟨tight _ (by decide), (tight 1 (by decide)).trans_le (by decide), tight _ (by decide),
      tight _ (by decide), tight _ (by decide)⟩
  · change (integer x : F) = ((leBytes (abytes u) % 2^255 % prime : Nat) : F)
    rw [eq, ZMod.natCast_mod]

private theorem encode_loop_spec (x : Fe) (u : Array U8 32#usize) (i : Usize)
    (hx : Tight x) (hi : i.val ≤ 255) (hp : PrefixBits u 8 i.val (integer x).testBit) :
    encode_loop x u i ⦃ r => PrefixBits r 8 255 (integer x).testBit ⦄ := by
  unfold encode_loop
  split
  · rename_i lt
    have h8 : i.val/8 < u.val.length := by simp; scalar_tac
    have h51 : i.val/51 < x.val.length := by simp; scalar_tac
    step*
    case hp =>
      rw [a_post, i11_post]
      apply prefix_set _ _ _ _ hp (by decide) _ i8_post
      intro j
      rw [i10_post, UScalar.val_or, Nat.testBit_or, getElem!_pos _ _ (by omega), ← i9_post,
        i7_post, i6_post, limb_bit _ hx _ (by scalar_tac)]
      congr 1
      simp only [U8.size, U8.numBits, UScalarTy.numBits]
      apply shifted_bit i5.val (i.val%8) j 8 _ (by omega)
      rw [i5_post, UScalar.cast_val_eq, bit_post, UScalar.val_and, i4_post, i3_post]
      change ((i2.val >>> (i.val%51)) &&& 1) % 256 = _
      rw [low_bit, i2_post, limb, getElem!_pos x.val _ h51]
      simp only [i1_post]
      cases (x.val[i.val/51].val.testBit (i.val%51)) <;> rfl
  · simp only [WP.spec_ok]
    simpa [show i.val = 255 by scalar_tac] using hp
termination_by 255-i.val
decreasing_by scalar_decr_tac

def outputBytes (v : Nat) := (List.range 32).map fun i => (v >>> (8*i)) % 256

@[step] theorem encode_spec (x : Fe) (hx : Bounded x) :
    encode x ⦃ r => abytes r = outputBytes (repr x).val ⦄ := by
  unfold encode
  step with canonical_spec x hx as ⟨t, ht, he⟩
  step with encode_loop_spec t _ 0#usize ht (by decide) (prefix_zero _ _ _) as ⟨u, hu⟩
  simp only [primitives.wipe_lanes, bind_ok, WP.spec_ok]
  have val_eq : (repr x).val = integer t := by rw [repr, ZMod.val_natCast, he]
  apply List.ext_getElem (by simp [abytes, outputBytes])
  intro k hk _
  have hk' : k < u.val.length := by simpa [abytes] using hk
  simp only [outputBytes, List.getElem_map, List.getElem_range, abytes, val_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← getElem!_pos u.val _ hk', hu k (by simpa using hk') j]
  change _ = ((integer t >>> (8*k)) % 2^8).testBit j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mul_comm 8 k]
  by_cases h : k*8+j < 255
  · simp [h]
  · have hz := Nat.testBit_eq_false_of_lt ((tight_integer ht).trans_le (Nat.pow_le_pow_right
        (by decide) (by omega : 255 ≤ k*8+j)))
    simp [hz]

end qum.x25519
