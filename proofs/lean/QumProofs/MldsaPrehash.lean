import QumProofs.MldsaShakeParts
import QumProofs.KeccakPrims

open Aeneas Aeneas.Std Result

namespace qum.mldsa

private theorem copied_array {n : Usize} (a : Array U8 n) (before dst src : Slice U8) (off : Nat)
    (back : Slice U8 → Array U8 n) (ha : before.val = a.val) (hb : back = a.from_slice)
    (hc : dst.val = before.val.setSlice! off src.val) :
    abytes (back dst) = (abytes a).setSlice! off (bvals src) := by
  obtain ⟨he,hl⟩ := copy_into a before dst src off ha hc
  rw [hb,abytes_from_slice _ _ hl,he]

private theorem copied_context_prefix (a : Array U8 66#usize) (tr : Slice U8) (h : tr.length = 64) :
    (abytes a).setSlice! 0 (bvals tr) = bvals tr ++ (abytes a).drop 64 := by
  rw [setSlice_eq _ _ _ (by simp [bvals_length,abytes_length,h])]
  simp [bvals_length,h]

private theorem pure_prefix (tr context : Slice U8) (a : Array U8 66#usize)
    (htr : tr.length = 64) (hctx : context.length < 256) (h : abytes a = bvals tr ++ [0,0]) :
    (do
      let len ← lift (UScalar.cast .U8 context.len)
      let out ← Array.update a 65#usize len
      ok (out,66#usize)) ⦃ buf len =>
        len.val ≤ 66 ∧ (abytes buf).take len.val = bvals tr ++ [0,context.length] ⦄ := by
  step as ⟨count,hCount⟩
  have hc : count.val = context.length := by rw [hCount,UScalar.cast_val_eq]; simp [hctx]
  step as ⟨buf,hBuf⟩
  have hBytes : abytes buf = (abytes a).set 65 count.val := by
    rw [hBuf]
    simp [abytes,Array.set_val_eq,List.map_set]
  have ht : (bvals tr).length = 64 := (bvals_length tr).trans htr
  rw [hBytes,h,hc,List.set_append_right _ _ (by rw [ht]; decide),ht]
  simp [ht]

/-- The message digest binds the public context framing when signing in pure mode. -/
theorem message_hash_spec (tr : Slice U8) (pure : Bool) (context message : Slice U8)
    (out : Array U8 64#usize) (htr : tr.length = 64) (hctx : context.length < 256) :
    message_hash tr pure context message out ⦃ digest =>
      abytes digest = Fips202.shake256
        (bvals tr ++ (if pure then [0,context.length] else []) ++ bvals context ++ bvals message) 64 ⦄ := by
  unfold message_hash
  let initial := Array.repeat 66#usize 0#u8
  step as ⟨dst,back,hDst,hBack⟩
  step as ⟨copied,hCopy⟩
  let base := back copied
  have hb : abytes base = bvals tr ++ [0,0] := by
    rw [copied_array initial dst copied tr 0 back hDst hBack hCopy,
      copied_context_prefix _ tr htr]
    simp [initial,abytes_repeat]
  have hFrame : (if pure then do
        let len ← lift (UScalar.cast .U8 context.len)
        let a ← Array.update base 65#usize len
        ok (a,66#usize)
      else ok (base,64#usize)) ⦃ buf len => len.val ≤ 66 ∧
        (abytes buf).take len.val = bvals tr ++ (if pure then [0,context.length] else []) ⦄ := by
    cases pure
    · simp [hb,List.take_left' (by rw [bvals_length,htr])]
    · simp only [↓reduceIte]
      exact pure_prefix tr context base htr hctx hb
  step with hFrame as ⟨buffer,len,hLen,hData⟩
  step as ⟨header,hHeader,hSize⟩
  have hPrefix : bvals header = (abytes buffer).take len.val := by
    simp [bvals,hHeader,List.slice,List.map_take,abytes]
  step with keccak.shake256_parts_spec header context message out as ⟨hash,hHash⟩
  step
  step
  rw [hHash,hPrefix,hData]

/-- The per-signature private seed binds the key, fresh randomness and digest in
    Algorithm 7's byte order. -/
theorem private_seed_spec (key : Slice U8) (rnd : Array U8 32#usize) (mu out : Array U8 64#usize)
    (hkey : key.length = 32) :
    private_seed key rnd mu out ⦃ seed =>
      abytes seed = Fips202.shake256 (bvals key ++ abytes rnd ++ abytes mu) 64 ⦄ := by
  unfold private_seed
  let initial := Array.repeat 128#usize 0#u8
  step as ⟨dst,back,hDst,hBack⟩
  step as ⟨withKey,hKey⟩
  have h1 := copied_array initial dst withKey key 0 back hDst hBack hKey
  step as ⟨dst1,back1,hd1,hb1⟩
  step as ⟨rndSlice,hrnd⟩
  step as ⟨withRnd,hRnd⟩
  have h2 := copied_array _ dst1 withRnd rndSlice 32 back1 hd1 hb1 hRnd
  step as ⟨dst2,back2,hd2,hb2⟩
  step as ⟨muSlice,hmu⟩
  step as ⟨withMu,hMu⟩
  have h3 := copied_array _ dst2 withMu muSlice 64 back2 hd2 hb2 hMu
  step as ⟨input,hInput⟩
  have hData : bvals input = bvals key ++ abytes rnd ++ abytes mu := by
    rw [hInput,bvals_to_slice,h3,h2,h1,hrnd,hmu,bvals_to_slice,bvals_to_slice]
    have hl : (abytes initial).length = (bvals key).length + (abytes rnd).length + (abytes mu).length + ([] : List Nat).length := by
      simp [initial,abytes_length,bvals_length,hkey]
    have h := fill4 (abytes initial) (bvals key) (abytes rnd) (abytes mu) [] hl
    simpa [setSlice_nil,bvals_length,abytes_length,hkey] using h
  step as ⟨dst3,back3,hd3,hb3⟩
  step with keccak.shake256_spec input dst3 as ⟨digest,hL,hDigest⟩
  step
  step
  have hl : dst3.length = (64#usize).val := by rw [Slice.length,hd3,Array.length_eq]
  rw [hb3,abytes_from_slice _ _ (hL.trans hl),hDigest,hData,hl]
  rfl

end qum.mldsa
