import QumProofs.Blake2b
import QumProofs.Rfc9106

open Aeneas Aeneas.Std Result qum.blake2b

namespace qum.kdf.algorithm

abbrev Block := Array U64 128#usize
abbrev Registers := Array U64 16#usize

@[step] theorem blamka_spec (a b : U64) :
    blamka a b ⦃ out => out.bv = RFC9106.blamka a.bv b.bv ⦄ := by
  simp [blamka, lift, bind_ok, WP.spec_ok, RFC9106.blamka,
    core.num.U64.wrapping_mul, UScalar.wrapping_mul]

@[step] theorem mix_spec (v : Registers) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    mix v a b c d ⦃ out => wordValues out =
      RFC9106.mix (wordValues v) a.val b.val c.val d.val ⦄ := by
  unfold mix
  simp only [lift, bind_ok]
  repeat (first | step with index_word | step with update_word | step with blamka_spec)
  simp_all only [RFC9106.mix, xor_bv, rotate_bv]
  rfl

attribute [local irreducible] RFC9106.mix

@[step] theorem permute_spec (v : Registers) :
    permute v ⦃ out => wordValues out = RFC9106.permute (wordValues v) ⦄ := by
  unfold permute
  repeat (step with mix_spec)
  simp_all only [RFC9106.permute]

private theorem get_set {α : Type} [Inhabited α] (l : List α) (x : α) (i j : Nat)
    (hj : j < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  rw [getElem!_pos _ _ (by simpa using hj), getElem!_pos l j hj]
  by_cases he : j = i
  · subst j
    simp
  · simp [he, List.getElem_set_ne (Ne.symm he)]

private theorem gather_spec (block : Block) (start stride : Usize) (v : Registers) (i : Usize)
    (hbound : ∀ j < 16, RFC9106.registerWord start.val stride.val j < 128)
    (hprefix : ∀ j < i.val, j < 16 →
      (wordValues v)[j]! = (wordValues block)[RFC9106.registerWord start.val stride.val j]!) :
    permute_registers_loop0 block start stride v i ⦃ out =>
      wordValues out = (List.range 16).map (fun j =>
        (wordValues block)[RFC9106.registerWord start.val stride.val j]!) ⦄ := by
  unfold permute_registers_loop0
  split
  · have hlt : i.val < 16 := by scalar_tac
    have hi := hbound i.val hlt
    unfold RFC9106.registerWord at hi
    step*
    case hprefix =>
      intro j hj hj16
      rw [a_post, wordValues_set, get_set _ _ _ _ (by simpa using hj16)]
      by_cases he : j = i.val
      · subst j
        have hindex : i5.val = RFC9106.registerWord start.val stride.val i.val := by
          simp [RFC9106.registerWord, i5_post, i4_post, i3_post, i2_post, i1_post]
        rw [ite_eq_left rfl, ← hindex, wordValues_get block _ (by scalar_tac), i6_post]
      · simp [he, hprefix j (by scalar_tac) hj16]
  · simp only [WP.spec_ok]
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj16 : j < 16 := by simpa using hj
      simpa only [getElem!_pos (wordValues v) j hj, List.getElem_map, List.getElem_range] using
        hprefix j (by scalar_tac) hj16
termination_by 16-i.val
decreasing_by scalar_decr_tac

private theorem scatter_spec (block : Block) (start stride : Usize) (v : Registers) (i : Usize)
    (hbound : ∀ j < 16, RFC9106.registerWord start.val stride.val j < 128) :
    permute_registers_loop1 block start stride v i ⦃ out =>
      wordValues out = (List.range' i.val (16-i.val)).foldl
        (fun b j => b.set (RFC9106.registerWord start.val stride.val j) (wordValues v)[j]!)
        (wordValues block) ⦄ := by
  unfold permute_registers_loop1
  split
  · have hlt : i.val < 16 := by scalar_tac
    have hi := hbound i.val hlt
    unfold RFC9106.registerWord at hi
    step with index_word as ⟨word, hw⟩
    step*
    rw [out_post, show 16-i.val = (16-i7.val)+1 by scalar_tac, List.range'_succ, List.foldl_cons,
      a_post, wordValues_set, hw, i6_post, i5_post, i4_post, i3_post, i2_post, i7_post,
      RFC9106.registerWord]
  · simp [show 16-i.val = 0 by scalar_tac]
termination_by 16-i.val
decreasing_by scalar_decr_tac

@[step] theorem permute_registers_spec (block : Block) (start stride : Usize)
    (hbound : ∀ j < 16, RFC9106.registerWord start.val stride.val j < 128) :
    permute_registers block start stride ⦃ out => wordValues out =
      RFC9106.permuteRegisters (wordValues block) start.val stride.val ⦄ := by
  unfold permute_registers
  step with gather_spec block start stride (Array.repeat 16#usize 0#u64) 0#usize hbound (by simp)
    as ⟨v, hv⟩
  step with permute_spec as ⟨p, hp⟩
  step with scatter_spec block start stride p 0#usize hbound as ⟨out, ho⟩
  simp [primitives.wipe_lanes, RFC9106.permuteRegisters, ho, hp, hv, List.range_eq_range']

private theorem xor_loop_spec (dst src orig : Block) (i : Usize)
    (hbuf : ∀ j < 128, (wordValues dst)[j]! =
      if j < i.val then (wordValues orig)[j]! ^^^ (wordValues src)[j]! else (wordValues orig)[j]!) :
    xor_block_loop dst src i ⦃ out =>
      wordValues out = RFC9106.xorBlock (wordValues orig) (wordValues src) ⦄ := by
  unfold xor_block_loop
  split
  · have hlt : i.val < 128 := by scalar_tac
    simp only [lift, bind_ok]
    step with index_word as ⟨y, hy⟩
    step with index_word as ⟨x, hx⟩
    step with update_word as ⟨buf, hbuf'⟩
    step as ⟨k, hk⟩
    have hn : ∀ j < 128, (wordValues buf)[j]! =
        if j < k.val then (wordValues orig)[j]! ^^^ (wordValues src)[j]! else (wordValues orig)[j]! := by
      intro j hj
      rw [hbuf', get_set _ _ _ _ (by simpa using hj)]
      by_cases he : j = i.val
      · subst j
        simp [hk, hx, hy, hbuf i.val hlt]
      · have hcompare : j < i.val ↔ j < k.val := by omega
        simp [he, hbuf j hj, hcompare]
    step with xor_loop_spec buf src orig k hn as ⟨out, ho⟩
    exact ho
  · simp only [WP.spec_ok, RFC9106.xorBlock]
    apply List.ext_getElem
    · simp
    · intro j hj hs
      have hj' : j < 128 := by simpa using hj
      have hip : j < i.val := by scalar_tac
      have hx := hbuf j hj'
      simp only [hip, ite_true, List.getElem_zipWith, getElem!_pos (wordValues dst) j hj,
        getElem!_pos (wordValues orig) j (by simpa using hj'), getElem!_pos (wordValues src) j
          (by simpa using hj')] at hx ⊢
      exact hx
termination_by 128-i.val
decreasing_by scalar_decr_tac

@[step] theorem xor_block_spec (dst src : Block) :
    xor_block dst src ⦃ out =>
      wordValues out = RFC9106.xorBlock (wordValues dst) (wordValues src) ⦄ := by
  exact xor_loop_spec dst src dst 0#usize (by simp)

private theorem rows_spec (b : Block) (row : Usize) :
    compress_loop0 b row ⦃ out => wordValues out = (List.range' row.val (8-row.val)).foldl
      (fun z r => RFC9106.permuteRegisters z (16*r) 2) (wordValues b) ⦄ := by
  unfold compress_loop0
  split
  · step as ⟨start, hstart⟩
    step with permute_registers_spec b start 2#usize
      (by intro i hi; unfold RFC9106.registerWord; scalar_tac) as ⟨z, hz⟩
    step as ⟨r, hr⟩
    step with rows_spec z r as ⟨out, ho⟩
    rw [ho, show 8-row.val = (8-r.val)+1 by scalar_tac, List.range'_succ,
      List.foldl_cons, hz, hr, hstart]
  · simp [show 8-row.val = 0 by scalar_tac]
termination_by 8-row.val
decreasing_by scalar_decr_tac

private theorem columns_spec (b : Block) (col : Usize) :
    compress_loop1 b col ⦃ out => wordValues out = (List.range' col.val (8-col.val)).foldl
      (fun z c => RFC9106.permuteRegisters z (2*c) 16) (wordValues b) ⦄ := by
  unfold compress_loop1
  split
  · step as ⟨start, hstart⟩
    step with permute_registers_spec b start 16#usize
      (by intro i hi; unfold RFC9106.registerWord; scalar_tac) as ⟨z, hz⟩
    step as ⟨c, hc⟩
    step with columns_spec z c as ⟨out, ho⟩
    rw [ho, show 8-col.val = (8-c.val)+1 by scalar_tac, List.range'_succ,
      List.foldl_cons, hz, hc, hstart]
  · simp [show 8-col.val = 0 by scalar_tac]
termination_by 8-col.val
decreasing_by scalar_decr_tac

@[step] theorem compress_spec (x y : Block) :
    compress x y ⦃ out =>
      wordValues out = RFC9106.compress (wordValues x) (wordValues y) ⦄ := by
  unfold compress
  step with xor_block_spec as ⟨r, hr⟩
  step with rows_spec as ⟨q, hq⟩
  step with columns_spec as ⟨z, hz⟩
  step with xor_block_spec as ⟨out, ho⟩
  simp [primitives.wipe_lanes, RFC9106.compress, ho, hz, hq, hr, List.range_eq_range']

end qum.kdf.algorithm
