import QumProofs.Keccak
import QumProofs.KeccakBytes
import QumProofs.Kpke
open Aeneas Aeneas.Std Result

namespace qum.keccak

/-- Byte suffix used by the reference absorption loop. -/
def pad (n delimiter : Nat) : List Nat :=
  if n = 1 then [delimiter ||| 128] else delimiter :: List.replicate (n-2) 0 ++ [128]

/-- FIPS 202 §3.1.2 and Appendix B.1 place the low bit of a byte first. -/
def byteBits (b : Nat) := (List.range 8).map (fun i => b.testBit i)

private theorem bits_zeros (n : Nat) :
    (List.replicate n 0).flatMap byteBits = List.replicate (8*n) false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add]
    rfl

/-- For every positive number of padding bytes the delimiter encodes §6's
    domain string and Algorithm 9's 1, zeroes, 1, even in a single byte. -/
theorem padding_bits_spec (n : Nat) (hn : 0 < n) (xof : Bool) :
    let domain := if xof then [true,true,true,true] else [false,true]
    let d := if xof then 31 else 6
    (pad n d).flatMap byteBits =
      domain ++ [true] ++ List.replicate (8*n-domain.length-2) false ++ [true] := by
  let domain := if xof then [true,true,true,true] else [false,true]
  let d : Nat := if xof then 31 else 6
  change (pad n d).flatMap byteBits = domain ++ [true] ++ _ ++ [true]
  have hd : byteBits d = domain ++ [true] ++ List.replicate (7-domain.length) false := by
    cases xof <;> decide
  have hl : domain.length ≤ 4 := by cases xof <;> decide
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => cases xof <;> decide
    | succ k =>
      simp only [pad, Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte,
        List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil]
      change byteBits d ++ ((List.replicate k 0).flatMap byteBits ++ byteBits 128) = _
      rw [hd, bits_zeros, show byteBits 128 = List.replicate 7 false ++ [true] by decide,
        show 8*(k+2)-domain.length-2 = (7-domain.length) + (8*k+7) by omega,
        List.replicate_add, List.replicate_add]
      simp [List.append_assoc]

def absorbStep (data : List Nat) (rate : Nat) (a : Fips202.State) (k : Nat) :=
  Fips202.keccakF1600 ((List.range' 0 rate).foldl
    (mixByte (fun i => data[k*rate+i]!)) a)

theorem spec_absorb_fold (msg : List Nat) (rate delimiter : Nat) :
    let data := msg ++ pad (rate - msg.length % rate) delimiter
    Fips202.absorb rate delimiter msg =
      (List.range' 0 (data.length / rate)).foldl (absorbStep data rate) (_root_.Array.replicate 25 0) := by
  unfold absorbStep mixByte
  simp [Fips202.absorb, pad]

theorem fold_congr_mem {α β} (l : List α) (a : β) (f g : β → α → β)
    (h : ∀ k ∈ l, ∀ s, f s k = g s k) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    apply ih
    grind

theorem padded_length (r m d : Nat) (hr : 0 < r) :
    m + (pad (r - m % r) d).length = (m / r + 1)*r := by
  have hm := Nat.mod_lt m hr
  have he := Nat.mod_add_div m r
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m/r)]
  unfold pad
  split <;> simp <;> omega

theorem block_spec (a : State) (block : Slice U8) (hb : block.length ≤ 200)
    (data : List Nat) (r k : Nat) (hr : block.length = r)
    (atByte : ∀ i < r, (bvals block)[i]! = data[k*r+i]!) :
    absorb_block a block ⦃ out => lanes out = absorbStep data r (lanes a) k ⦄ := by
  unfold absorb_block
  step with absorb_bytes_spec a block 0#usize hb (by simp) as ⟨s, hs⟩
  step with keccak_f1600_spec s as ⟨out, ho⟩
  rw [ho, hs, absorbStep]
  simp only [Nat.sub_zero, hr]
  congr 1
  apply fold_congr_mem
  intro i hi a
  have h : i < r := by simpa using hi
  simp only [mixByte, atByte _ h]

private theorem full_blocks (input : Slice U8) (r : Usize) (a : State) (pos : Usize)
    (hpos : pos.val ≤ input.length) (hmin : 0 < r.val) (hmax : r.val ≤ 168)
    (k : Nat) (hk : pos.val = k*r.val) (suffixBytes : List Nat) :
    absorb_loop a input r pos ⦃ out p =>
      p.val = input.length / r.val * r.val ∧
      lanes out = (List.range' k (input.length/r.val-k)).foldl
        (absorbStep (bvals input ++ suffixBytes) r.val) (lanes a) ⦄ := by
  unfold absorb_loop
  step
  split
  · rename_i hge
    have hfit : pos.val+r.val ≤ input.length := by scalar_tac
    have hklt : k < input.length/r.val := by
      apply (Nat.le_div_iff_mul_le hmin).2
      simpa [Nat.succ_mul, ← hk] using hfit
    step
    step
    have hlen : s.length = r.val := by
      simp [Slice.length, s_post, List.slice, i2_post]; scalar_tac
    step with block_spec a s (by omega) (bvals input ++ suffixBytes) r.val k hlen
      (by intro j hj
          rw [getElem!_append_left' _ _ _ (by rw [bvals_length, ← hk]; omega)]
          have hs : bvals s = ((bvals input).drop pos.val).take (i2.val-pos.val) := by
            simp [bvals, s_post, List.slice, List.map_take, List.map_drop]
          rw [hs, i2_post, ← hk]
          simp [List.getElem!_eq_getElem?_getD, hj, List.getElem?_drop]) as ⟨s', hs'⟩
    step with full_blocks input r s' i2 (by scalar_tac) hmin hmax (k+1)
      (by rw [Nat.add_mul, Nat.one_mul, ← hk, i2_post]) suffixBytes as ⟨out, p, hp, ho⟩
    refine ⟨hp, ?_⟩
    rw [show input.length/r.val-k = (input.length/r.val-(k+1))+1 by omega,
      List.range'_succ, List.foldl_cons, ← hs', ho]
  · rename_i hlt
    have he : input.length/r.val = k := by
      apply Nat.div_eq_of_lt_le
      · simpa [Nat.mul_comm] using (hk ▸ hpos)
      · rw [Nat.add_mul, Nat.one_mul, ← hk]; scalar_tac
    simp [he, hk]
termination_by input.length - pos.val
decreasing_by scalar_decr_tac

private theorem markLast (xs : List Nat) (v : Nat) (rest : List Nat) :
    let buf := xs ++ v :: rest
    (buf.set xs.length (buf[xs.length]! ||| 128)).take (xs.length+1) = xs ++ [v ||| 128] := by
  simp [List.take_append]

private theorem pad_buffer (xs : List Nat) (d r : Nat) (h : xs.length < r) (hr : r ≤ 168) :
    let buf := (xs ++ List.replicate (168-xs.length) 0).set xs.length d
    (buf.set (r-1) (buf[r-1]! ||| 128)).take r = xs ++ pad (r-xs.length) d := by
  dsimp only
  rw [show 168-xs.length = (167-xs.length)+1 by omega, List.replicate_succ,
    List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]
  by_cases he : r = xs.length+1
  · subst r
    simpa [pad] using markLast xs d (List.replicate (167-xs.length) 0)
  · let prefixBytes := xs ++ d :: List.replicate (r-xs.length-2) 0
    have hl : prefixBytes.length = r-1 := by simp [prefixBytes]; omega
    have expand : xs ++ d :: List.replicate (167-xs.length) 0 =
        prefixBytes ++ 0 :: List.replicate (168-r) 0 := by
      unfold prefixBytes
      rw [show 167-xs.length = (r-xs.length-2) + ((168-r)+1) by omega,
        List.replicate_add, List.replicate_succ]
      simp
    rw [expand, ← hl, show r = prefixBytes.length + 1 by omega, markLast]
    simp [prefixBytes, pad, show r-xs.length ≠ 1 by omega, hl, show r-1+1 = r by omega]

/-- Absorb all full blocks and the final padded block. The bound is the size
    of the Rust scratch array. This includes all three rates used by QUM. -/
@[step] theorem absorb_spec (input : Slice U8) (r : Usize) (d : U8)
    (hmin : 0 < r.val) (hmax : r.val ≤ 168) :
    absorb (Array.repeat 25#usize 0#u64) input r d
      ⦃ s => lanes s = Fips202.absorb r.val d.val (bvals input) ⦄ := by
  let padding := pad (r.val-input.length%r.val) d.val
  let q := input.length / r.val
  let data := bvals input ++ padding
  unfold absorb
  step with full_blocks input r _ 0#usize (by simp) hmin hmax 0 (by simp) padding as ⟨a, pos, hpos, ha⟩
  have hrem := Nat.mod_lt input.length hmin
  have he := Nat.mod_add_div input.length r.val
  have hm : input.length-pos.val = input.length%r.val := by
    rw [Nat.mul_comm] at hpos; omega
  have hp : pos.val ≤ input.length := by
    rw [Nat.mul_comm] at hpos; omega
  step*
  have hs1 : (bvals s1).length = input.length % r.val := by rw [bvals_length, s1_post1, hm]
  have hs2 := copy_into _ s s2 s1 0 s_post s2_post
  have h168 : (168#usize).val = 168 := rfl
  have htail : abytes (to_slice_mut_back s2) =
      bvals s1 ++ List.replicate (168-(bvals s1).length) 0 := by
    rw [to_slice_mut_back_post, abytes_from_slice _ _ hs2.2, hs2.1, abytes_repeat,
      setSlice_eq _ _ _ (by simp only [List.length_replicate, Nat.zero_add, h168]; omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, h168]
  have hd : abytes tail2 = (abytes (to_slice_mut_back s2)).set (bvals s1).length d.val := by
    rw [tail2_post]; simp [abytes, Array.set_val_eq, List.map_set, hs1, i1_post, hm]
  have hv : i4.val = (abytes tail2)[r.val-1]! ||| 128 := by
    have hl : i2.val < tail2.val.length := by scalar_tac
    rw [← i2_post, i4_post, UScalar.val_or, i3_post]
    simp [abytes, List.getElem?_eq_getElem hl]
  have hblock : bvals s3 = bvals s1 ++ padding := by
    have hb : bvals s3 = ((abytes tail2).set (r.val-1) i4.val).take r.val := by
      simp [bvals, abytes, s3_post, List.slice, tail3_post, Array.set_val_eq,
        List.map_take, List.map_set, i2_post]
    rw [hb, hv, hd, htail, pad_buffer _ _ _ (by omega) hmax, hs1]
  have hdrop : bvals s3 = data.drop pos.val := by
    rw [hblock, List.drop_append_of_le_length (by simpa [bvals_length] using hp)]
    simp [bvals, s1_post, List.map_drop]
  step with block_spec a s3 (by omega) data r.val q s3_post1
    (by intro j hj; rw [hdrop]; simp [List.getElem!_eq_getElem?_getD, hpos, q]) as ⟨out, ho⟩
  step*
  have hl : data.length = (q+1)*r.val := by
    simpa only [data, padding, q, List.length_append, bvals_length] using
      padded_length r.val input.length d.val hmin
  rw [spec_absorb_fold]
  simp only [bvals_length]
  change lanes out = (List.range' 0 (data.length / r.val)).foldl (absorbStep data r.val) _
  rw [hl, Nat.mul_div_cancel _ hmin, List.range'_1_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Nat.zero_add, ho]
  congr 1


def squeezeStep (r n : Nat) (acc : Fips202.State × List Nat) (k : Nat) :=
  let state := if k > 0 then Fips202.keccakF1600 acc.1 else acc.1
  (state, acc.2 ++ Fips202.rateBytes state (min r (n-k*r)))

theorem spec_sponge_fold (input : List Nat) (r d n : Nat) :
    Fips202.sponge r d input n = ((List.range' 0 ((n+r-1)/r)).foldl (squeezeStep r n)
      (Fips202.absorb r d input, [])).2 := by
  let emit (i : Nat) (a : Fips202.State) (out : _root_.Array Nat) :=
    (a, out ++ (Fips202.rateBytes a (min r (n-i*r))).toArray)
  let advance (i : Nat) (a : Fips202.State) := if i > 0 then Fips202.keccakF1600 a else a
  let arrStep (p : Fips202.State × _root_.Array Nat) (i : Nat) := emit i (advance i p.1) p.2
  let toArrays (p : Fips202.State × List Nat) := (p.1, p.2.toArray)
  have body (i : Nat) (p : Fips202.State × _root_.Array Nat) :
      (if i>0 then pure (.yield (emit i (Fips202.keccakF1600 p.1) p.2))
       else pure (.yield (emit i p.1 p.2)) : Id (ForInStep _)) = pure (.yield (arrStep p i)) := by
    split <;> simp_all [arrStep, advance]
  change (forIn [:((n+r-1)/r)] (Fips202.absorb r d input, #[])
    (fun i p => if i>0 then pure (.yield (emit i (Fips202.keccakF1600 p.1) p.2))
                else pure (.yield (emit i p.1 p.2))) : Id _).2.toList = _
  simp only [body, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  have eq := List.foldl_hom toArrays (g₁ := squeezeStep r n) (g₂ := arrStep)
    (l := List.range' 0 ((n+r-1)/r)) (init := (Fips202.absorb r d input, []))
    (by intro p i; simp [arrStep, toArrays, emit, advance, squeezeStep])
  simpa [toArrays, pure] using congrArg (fun p => p.2.toList) eq

private theorem blocks_le (n r k : Nat) (hr : 0 < r) :
    (n+r-1)/r ≤ k ↔ n ≤ k*r := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.succ_mul]
  omega

private theorem squeeze_blocks (r : Usize) (out : Slice U8) (state : State) (pos : Usize)
    (k n : Nat) (hmin : 0 < r.val) (hmax : r.val ≤ 168) (hlen : out.length = n)
    (hp : pos.val = min (k*r.val) n) (hk : k ≤ (n+r.val-1)/r.val) :
    sponge_loop r out state pos ⦃ done _ => done.length = n ∧ bvals done =
      ((List.range' k ((n+r.val-1)/r.val-k)).foldl (squeezeStep r.val n)
        (lanes state, (bvals out).take pos.val)).2 ⦄ := by
  unfold sponge_loop
  dsimp only
  split
  · rename_i hlt
    have hn : pos.val < n := by scalar_tac
    have hpk : pos.val = k*r.val := by omega
    have hklt : k < (n+r.val-1)/r.val := by
      by_contra! h
      have := (blocks_le n r.val k hmin).1 h
      omega
    have hpos : 0#usize < pos ↔ 0 < k := by
      change 0 < pos.val ↔ _
      rw [hpk]
      constructor
      · intro h; by_contra! e; simp [show k=0 by omega] at h
      · exact fun h => Nat.mul_pos h hmin
    have advance : (if pos > 0#usize then keccak_f1600 state else ok state)
        ⦃ s => lanes s = if k>0 then Fips202.keccakF1600 (lanes state) else lanes state ⦄ := by
      split
      · rename_i hh
        simpa [hpos.1 hh] using keccak_f1600_spec state
      · rename_i hh
        simp [show ¬0<k by simpa [hpos] using hh]
    step with advance as ⟨a, ha⟩
    step
    step
    have hc : count.val = min r.val (n-pos.val) := by
      simp [count_post, i2_post, hlen]
    step
    have hend : i3.val = min ((k+1)*r.val) n := by rw [Nat.add_mul, Nat.one_mul, ← hpk]; omega
    have hle : i3.val ≤ out.length := by omega
    step
    step with squeeze_block_spec a s (by omega) as ⟨s1, hlen1, hbytes⟩
    have hback : (index_mut_back s1).length = n := by
      simp [s_post2, Slice.length, Slice.setSlice!_val, ← hlen]
    step with squeeze_blocks r (index_mut_back s1) a i3 (k+1) n hmin hmax hback hend
      (by omega) as ⟨done, _, hd, ho⟩
    refine ⟨hd, ?_⟩
    have hwrite : (bvals (index_mut_back s1)).take i3.val = (bvals out).take pos.val ++ bvals s1 := by
      rw [s_post2]
      have hfit : pos.val + (bvals s1).length ≤ (bvals out).length := by simp only [bvals_length]; omega
      have hbytes' : bvals (out.setSlice! pos.val s1.val) = (bvals out).setSlice! pos.val (bvals s1) := by
        simp [bvals, Slice.setSlice!_val]
      rw [hbytes', setSlice_eq _ _ _ hfit]
      have H : ((bvals out).take pos.val ++ bvals s1).length = i3.val := by
        simp only [List.length_append, List.length_take, bvals_length, hlen, Nat.min_eq_left (Nat.le_of_lt hn)]
        omega
      rw [← H, List.take_append_length]
    rw [show (n+r.val-1)/r.val-k = ((n+r.val-1)/r.val-(k+1))+1 by omega,
      List.range'_succ, List.foldl_cons, ho, hwrite, hbytes, ha]
    simp only [squeezeStep, s_post1, i3_post, Nat.add_sub_cancel_left, hc, hpk]
  · rename_i hge
    have he : pos.val = n := by scalar_tac
    have hc := (blocks_le n r.val k hmin).2 (show n ≤ k*r.val by omega)
    simp [he, hlen, Nat.sub_eq_zero_of_le hc, List.take_of_length_le (show (bvals out).length ≤ n by simp [bvals_length, hlen])]
termination_by n-pos.val
decreasing_by omega

/-- For every Rust input and output slice, including a zero-length output,
    the sponge succeeds and fills the output with the reference bytes. -/
@[step] theorem sponge_spec (input : Slice U8) (r : Usize) (d : U8) (out : Slice U8)
    (hmin : 0 < r.val) (hmax : r.val ≤ 168) :
    sponge input r d out ⦃ s => s.length = out.length ∧
      bvals s = Fips202.sponge r.val d.val (bvals input) out.length ⦄ := by
  unfold sponge
  step with absorb_spec input r d hmin hmax as ⟨a, ha⟩
  step with squeeze_blocks r out a 0#usize 0 out.length hmin hmax rfl (by simp) (Nat.zero_le _) as ⟨s, _, hl, hs⟩
  simp only [primitives.wipe_lanes, bind_ok, WP.spec_ok]
  exact ⟨hl, by simpa [spec_sponge_fold, ha] using hs⟩

/-- The sequence of rate blocks consumed by the incremental SHAKE128 reader. -/
def shake128Blocks : Nat → Fips202.State → List Nat
  | 0, _ => []
  | k+1, s => Fips202.rateBytes s 168 ++ shake128Blocks k (Fips202.keccakF1600 s)

private theorem fold_blocks (more k : Nat) (s : Fips202.State) (pre : List Nat) :
    ((List.range' k more).foldl (squeezeStep 168 ((k+more)*168)) (s, pre)).2 =
      pre ++ shake128Blocks more (if k>0 then Fips202.keccakF1600 s else s) := by
  induction more generalizing k s pre with
  | zero => simp [shake128Blocks]
  | succ m ih =>
    rw [List.range'_succ, List.foldl_cons, show k+(m+1) = k+1+m by omega, ih]
    simp [squeezeStep, shake128Blocks, Nat.min_eq_left (show 168 ≤ (k+1+m)*168-k*168 by omega),
      List.append_assoc]

theorem shake128Blocks_spec (msg : List Nat) (n : Nat) :
    shake128Blocks n (Fips202.absorb 168 31 msg) = Fips202.shake128 msg (168*n) := by
  rw [Fips202.shake128, spec_sponge_fold]
  rw [show (168*n+168-1)/168 = n by omega]
  simpa [Nat.mul_comm] using (fold_blocks n 0 (Fips202.absorb 168 31 msg) []).symm

end qum.keccak
