import QumProofs.MldsaPacking
import QumProofs.MldsaBounds

open Aeneas Aeneas.Std Result

namespace qum.mldsa

open arith (Coefficients Canonical toPoly)
open qum.mldsa.sampling (takeMapped)

abbrev PolyVector := Array Coefficients 8#usize

theorem copy_slice (dst : Slice U8) (offset : Usize) (src : Slice U8)
    (h : offset.val+src.length ≤ dst.length) :
    kpke.copy_bytes dst offset src ⦃ out => out.length = dst.length ∧
      bvals out = (bvals dst).take offset.val ++ bvals src ++
        (bvals dst).drop (offset.val+src.length) ⦄ := by
  step with copy_bytes_spec dst offset src h as ⟨out, ho⟩
  refine ⟨by rw [Slice.length, ho, List.length_setSlice!], ?_⟩
  unfold bvals
  rw [ho, map_setSlice, setSlice_eq _ _ _ (by simpa using h), List.length_map]

theorem write_slice (dst src : Slice U8) (lo hi : Nat)
    (hl : lo ≤ hi) (hh : hi ≤ dst.length) (hs : src.length = hi-lo) :
    let out := dst.setSlice! lo src.val
    out.length = dst.length ∧
      (bvals out).take hi = (bvals dst).take lo ++ bvals src := by
  dsimp only
  have hVal : bvals (dst.setSlice! lo src.val) = (bvals dst).setSlice! lo (bvals src) := by
    simp [bvals, Slice.setSlice!_val]
  refine ⟨by simp [Slice.length, Slice.setSlice!_val], ?_⟩
  rw [hVal, setSlice_eq _ _ _ (by simp only [bvals_length]; omega), bvals_length, hs]
  apply List.take_left'
  simp only [List.length_append, List.length_take, bvals_length, hs, Nat.min_eq_left (by omega : lo ≤ dst.length)]
  omega

theorem vector_value (a : PolyVector) (i : Usize) (hi : i.val < 8)
    (x : Coefficients) (h : x = a.val[i.val]'(by simpa using hi)) :
    x = a.val[i.val]! := by
  rw [getElem!_pos a.val _ (by simpa using hi), ← h]

theorem rest_polys (a : PolyVector) (rows i : Nat) (hi : i < rows) (hr : rows ≤ 8) :
    (takeMapped toPoly a rows).drop i =
      toPoly a.val[i]! :: (takeMapped toPoly a rows).drop (i+1) := by
  have ha : i < a.val.length := by simp; omega
  have ht : i < (a.val.take rows).length := by simp; omega
  simp only [takeMapped, ← List.map_drop]
  conv_lhs => rw [List.drop_eq_getElem_cons ht]
  simp [getElem!_pos a.val i ha]

private theorem pk_encode_loop_spec (p : Params) (t1 : PolyVector) (pk : Slice U8) (i : Usize)
    (hk : p.k.val ≤ 8) (hi : i.val ≤ p.k.val) (hl : pk.length = 32+320*p.k.val)
    (ht : ∀ j < p.k.val, ∀ v ∈ t1.val[j]!.val, v.val < 1024) :
    pk_encode_loop p t1 pk i ⦃ out => out.length = pk.length ∧ bvals out =
      (bvals pk).take (32+320*i.val) ++
        ((takeMapped toPoly t1 p.k.val).drop i.val).flatMap (Fips204.simpleBitPack 10) ⦄ := by
  unfold pk_encode_loop
  split
  · rename_i hit
    have hj : i.val < p.k.val := hit
    step as ⟨off, ho⟩
    step as ⟨lo, hLo⟩
    step as ⟨a, ha⟩
    have ht1 : a = t1.val[i.val]! := vector_value t1 i (by omega) a ha
    have hA : ∀ v ∈ a.val, v.val < 1024 := by rw [ht1]; exact ht _ hj
    have hCan : Canonical a := by intro v hv; have := hA v hv; simp [Fips204.q]; omega
    step as ⟨endPos,hEnd⟩
    step as ⟨src,back,_,hsLen,hb⟩
    have hs : src.length = 32*(10#usize).val := by rw [hsLen,hEnd]; scalar_tac
    step with codec.simple_bit_pack_spec a 10#usize src (by decide) hCan (by exact hA) hs
      as ⟨packed,hLen,hp⟩
    step as ⟨next,hNext⟩
    have hWrite : (back packed).length = pk.length ∧
        (bvals (back packed)).take endPos.val = (bvals pk).take lo.val ++ bvals packed := by
      rw [hb]
      exact write_slice pk packed lo.val endPos.val (by omega) (by scalar_tac) (hLen.trans hsLen)
    step with pk_encode_loop_spec p t1 (back packed) next hk (by omega) (hWrite.1.trans hl) ht
      as ⟨out,hOut,hSpec⟩
    refine ⟨hOut.trans hWrite.1,?_⟩
    have hEnd' : 32+320*next.val = endPos.val := by scalar_tac
    have hLo' : lo.val = 32+320*i.val := by scalar_tac
    rw [hSpec, hEnd', hWrite.2, hp, hLo', ht1, hNext, rest_polys _ _ _ hj hk]
    simp [List.append_assoc]
  · rename_i hstop
    have he : i.val = p.k.val := by scalar_tac
    have hdrop : (takeMapped toPoly t1 p.k.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      simp [takeMapped,he]
    rw [hdrop,he,← hl, ← bvals_length pk]
    simp [bvals_length]
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

/-- FIPS 204 Algorithm 22 encodes the public seed and rounded coefficients. -/
theorem pk_encode_spec (p : Params) (rho : Slice U8) (t1 : PolyVector) (pk : Slice U8)
    (hk : p.k.val ≤ 8) (hr : rho.length = 32) (hl : pk.length = 32+320*p.k.val)
    (ht : ∀ j < p.k.val, ∀ v ∈ t1.val[j]!.val, v.val < 1024) :
    pk_encode p rho t1 pk ⦃ out => out.length = pk.length ∧
      bvals out = Fips204.pkEncode (bvals rho) (takeMapped toPoly t1 p.k.val).toArray ⦄ := by
  unfold pk_encode
  step with copy_slice pk 0#usize rho (by scalar_tac) as ⟨mid,hL,hM⟩
  step with pk_encode_loop_spec p t1 mid 0#usize hk (by simp) (hL.trans hl) ht as ⟨out,hOut,hSpec⟩
  refine ⟨hOut.trans hL,?_⟩
  have h : (bvals mid).take 32 = bvals rho := by
    rw [hM]
    simp only [List.take_zero, List.nil_append]
    apply List.take_left'
    rw [bvals_length, hr]
  simpa [h, Fips204.pkEncode] using hSpec


/-- Each encoded coefficient fits in its unsigned field after subtracting
    the centered representative from the upper endpoint. -/
def FitsCoefficients (v : PolyVector) (rows width upper : Nat) : Prop :=
  ∀ i < rows, Canonical v.val[i]! ∧ ∀ x ∈ v.val[i]!.val,
    0 ≤ (upper : Int) - Fips204.centeredMod Fips204.q x.val ∧
      (upper : Int) - Fips204.centeredMod Fips204.q x.val < ((2^width : Nat) : Int)

private def packedTail (v : PolyVector) (rows i width upper : Nat) : List Nat :=
  ((takeMapped toPoly v rows).drop i).flatMap (Fips204.bitPack width upper)

private theorem emptyTail (v : PolyVector) (rows : Nat) :
    (takeMapped toPoly v rows).drop rows = [] := by
  apply List.drop_eq_nil_of_le
  simp [takeMapped]

private theorem cast_small (eta : U32) (he : eta.val ≤ 4) :
    (UScalar.hcast .I32 eta).val = eta.val := by
  rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega


private theorem encode_s1 (rows : Usize) (eta : U32) (width : Usize) (s : SecretPolys)
    (sk : Slice U8) (stride pos i : Usize) (hk : rows.val ≤ 8) (hi : i.val ≤ rows.val)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (he : eta.val ≤ 4) (hs : stride.val = 32*width.val)
    (hLen : pos.val + stride.val*(rows.val-i.val) ≤ sk.length)
    (hFits : FitsCoefficients s.s1 rows.val width.val eta.val) :
    sk_encode_loop0 rows eta width s sk stride pos i ⦃ same out stop =>
      same = s ∧ out.length = sk.length ∧ stop.val = pos.val+stride.val*(rows.val-i.val) ∧
      (bvals out).take stop.val = (bvals sk).take pos.val ++
        packedTail s.s1 rows.val i.val width.val eta.val ⦄ := by
  unfold sk_encode_loop0
  split
  · rename_i hit
    have hj : i.val < rows.val := hit
    have hRest : rows.val-i.val = (rows.val-(i.val+1))+1 := by omega
    have hEnd : pos.val+stride.val ≤ sk.length := by rw [hRest, Nat.mul_succ] at hLen; omega
    step as ⟨a,ha⟩
    have hA : a = s.s1.val[i.val]! := vector_value s.s1 i (by omega) a ha
    obtain ⟨hCan,hfit⟩ := hFits _ hj
    rw [← hA] at hCan hfit
    step as ⟨upper,hu⟩
    have hUpper : upper.val = eta.val := by rw [hu, cast_small eta he]
    step as ⟨endPos,hPos⟩
    step as ⟨buf,back,_,hBuf,hBack⟩
    have hSize : buf.length = 32*width.val := by rw [hBuf,hPos,← hs]; omega
    step with codec.bit_pack_spec a width upper buf hw hCan
      (by rw [hUpper]; exact hfit) (by rw [hUpper]; omega) hSize as ⟨packed,hl,hp⟩
    step as ⟨next,hNext⟩
    have hWrite : (back packed).length = sk.length ∧ (bvals (back packed)).take endPos.val =
        (bvals sk).take pos.val ++ bvals packed := by
      rw [hBack]
      exact write_slice sk packed pos.val endPos.val (by omega) (by omega) (hl.trans hBuf)
    have hRoom : endPos.val+stride.val*(rows.val-next.val) ≤ (back packed).length := by
      rw [hWrite.1,hNext,hPos]
      rw [hRest, Nat.mul_succ] at hLen
      omega
    step with encode_s1 rows eta width s (back packed) stride endPos next hk (by omega)
      hw he hs hRoom hFits as ⟨same,out,stop,hSame,hLen',hStop,hSpec⟩
    refine ⟨hSame,hLen'.trans hWrite.1,?_,?_⟩
    · rw [hStop,hPos,hNext,hRest,Nat.mul_succ]
      omega
    · have hU : upper.val.toNat = eta.val := by rw [hUpper]; simp
      rw [hSpec,hWrite.2,hp,hU,hA,hNext]
      simp only [packedTail, rest_polys s.s1 _ _ hj hk, List.flatMap_cons, List.append_assoc]
  · rename_i hstop
    have heq : i.val = rows.val := by scalar_tac
    simp [heq, packedTail, emptyTail]
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

private theorem encode_s2 (rows : Usize) (eta : U32) (width : Usize) (s : SecretPolys)
    (sk : Slice U8) (stride pos i : Usize) (hk : rows.val ≤ 8) (hi : i.val ≤ rows.val)
    (hw : 1 ≤ width.val ∧ width.val ≤ 20) (he : eta.val ≤ 4) (hs : stride.val = 32*width.val)
    (hLen : pos.val + stride.val*(rows.val-i.val) ≤ sk.length)
    (hFits : FitsCoefficients s.s2 rows.val width.val eta.val) :
    sk_encode_loop1 rows eta width s sk stride pos i ⦃ same out stop =>
      same = s ∧ out.length = sk.length ∧ stop.val = pos.val+stride.val*(rows.val-i.val) ∧
      (bvals out).take stop.val = (bvals sk).take pos.val ++
        packedTail s.s2 rows.val i.val width.val eta.val ⦄ := by
  unfold sk_encode_loop1
  split
  · rename_i hit
    have hj : i.val < rows.val := hit
    have hRest : rows.val-i.val = (rows.val-(i.val+1))+1 := by omega
    have hEnd : pos.val+stride.val ≤ sk.length := by rw [hRest, Nat.mul_succ] at hLen; omega
    step as ⟨a,ha⟩
    have hA : a = s.s2.val[i.val]! := vector_value s.s2 i (by omega) a ha
    obtain ⟨hCan,hfit⟩ := hFits _ hj
    rw [← hA] at hCan hfit
    step as ⟨upper,hu⟩
    have hUpper : upper.val = eta.val := by rw [hu, cast_small eta he]
    step as ⟨endPos,hPos⟩
    step as ⟨buf,back,_,hBuf,hBack⟩
    have hSize : buf.length = 32*width.val := by rw [hBuf,hPos,← hs]; omega
    step with codec.bit_pack_spec a width upper buf hw hCan
      (by rw [hUpper]; exact hfit) (by rw [hUpper]; omega) hSize as ⟨packed,hl,hp⟩
    step as ⟨next,hNext⟩
    have hWrite : (back packed).length = sk.length ∧ (bvals (back packed)).take endPos.val =
        (bvals sk).take pos.val ++ bvals packed := by
      rw [hBack]
      exact write_slice sk packed pos.val endPos.val (by omega) (by omega) (hl.trans hBuf)
    have hRoom : endPos.val+stride.val*(rows.val-next.val) ≤ (back packed).length := by
      rw [hWrite.1,hNext,hPos]
      rw [hRest, Nat.mul_succ] at hLen
      omega
    step with encode_s2 rows eta width s (back packed) stride endPos next hk (by omega)
      hw he hs hRoom hFits as ⟨same,out,stop,hSame,hLen',hStop,hSpec⟩
    refine ⟨hSame,hLen'.trans hWrite.1,?_,?_⟩
    · rw [hStop,hPos,hNext,hRest,Nat.mul_succ]
      omega
    · have hU : upper.val.toNat = eta.val := by rw [hUpper]; simp
      rw [hSpec,hWrite.2,hp,hU,hA,hNext]
      simp only [packedTail, rest_polys s.s2 _ _ hj hk, List.flatMap_cons, List.append_assoc]
  · rename_i hstop
    have heq : i.val = rows.val := by scalar_tac
    simp [heq, packedTail, emptyTail]
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

private theorem encode_t0 (rows : Usize) (s : SecretPolys) (sk : Slice U8) (pos i : Usize)
    (hk : rows.val ≤ 8) (hi : i.val ≤ rows.val) (hLen : sk.length = pos.val+416*(rows.val-i.val))
    (hFits : FitsCoefficients s.t0 rows.val 13 4096) :
    sk_encode_loop2 rows s sk pos i ⦃ out => out.length = sk.length ∧
      bvals out = (bvals sk).take pos.val ++ packedTail s.t0 rows.val i.val 13 4096 ⦄ := by
  unfold sk_encode_loop2
  split
  · rename_i hit
    have hj : i.val < rows.val := hit
    step as ⟨a,ha⟩
    have hA : a = s.t0.val[i.val]! := vector_value s.t0 i (by omega) a ha
    obtain ⟨hCan,hfit⟩ := hFits _ hj
    rw [← hA] at hCan hfit
    step as ⟨endPos,hEnd⟩
    step as ⟨buf,back,_,hBuf,hBack⟩
    have hSize : buf.length = 32*(13#usize).val := by rw [hBuf,hEnd]; scalar_tac
    step with codec.bit_pack_spec a 13#usize 4096#i32 buf (by decide) hCan hfit (by decide) hSize
      as ⟨packed,hL,hp⟩
    step as ⟨next,hNext⟩
    have hWrite : (back packed).length = sk.length ∧ (bvals (back packed)).take endPos.val =
        (bvals sk).take pos.val ++ bvals packed := by
      rw [hBack]
      exact write_slice sk packed pos.val endPos.val (by omega) (by scalar_tac) (hL.trans hBuf)
    have hRoom : (back packed).length = endPos.val+416*(rows.val-next.val) := by
      rw [hWrite.1,hLen,hEnd,hNext]
      scalar_tac
    step with encode_t0 rows s (back packed) endPos next hk (by omega) hRoom hFits
      as ⟨out,hOut,hSpec⟩
    refine ⟨hOut.trans hWrite.1,?_⟩
    rw [hSpec,hWrite.2,hp,hA,hNext]
    simp only [packedTail, rest_polys s.t0 _ _ hj hk, List.flatMap_cons,List.append_assoc]
  · rename_i hstop
    have heq : i.val = rows.val := by scalar_tac
    have hpos : pos.val = sk.length := by omega
    simp [heq,packedTail,emptyTail,hpos, ← bvals_length sk]
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

private theorem copied_take (bytes src : List Nat) (off endPos : Nat) (h1 : off ≤ bytes.length)
    (h2 : endPos = off+src.length) :
    (bytes.take off ++ src ++ bytes.drop endPos).take endPos = bytes.take off ++ src := by
  apply List.take_left'
  simp [List.length_take,Nat.min_eq_left h1,h2]

/-- FIPS 204 Algorithm 24 encodes the complete fixed-length signing key. -/
theorem sk_encode_spec (p : Params) (ref : Fips204.Params) (hp : p.Matches ref)
    (rho key : Slice U8) (tr : Array U8 64#usize) (s : SecretPolys) (sk : Slice U8)
    (hk : p.k.val ≤ 8) (hl : p.l.val ≤ 7) (heta : p.eta.val ≤ 4)
    (hwidth : 1 ≤ p.eta_width.val ∧ p.eta_width.val ≤ 20)
    (hr : rho.length = 32) (hkey : key.length = 32) (hLen : sk.length = ref.skLen)
    (hs1 : FitsCoefficients s.s1 p.l.val p.eta_width.val p.eta.val)
    (hs2 : FitsCoefficients s.s2 p.k.val p.eta_width.val p.eta.val)
    (ht0 : FitsCoefficients s.t0 p.k.val 13 4096) :
    sk_encode p rho key tr s sk ⦃ out => out.length = sk.length ∧
      bvals out = Fips204.skEncode ref (bvals rho) (bvals key) (abytes tr)
        (takeMapped toPoly s.s1 p.l.val).toArray (takeMapped toPoly s.s2 p.k.val).toArray
        (takeMapped toPoly s.t0 p.k.val).toArray ⦄ := by
  have hEta : p.eta_width.val = ref.etaWidth := hp.2.2.2.2.2.2.2.2.1
  have hLength : sk.length = 128+32*p.eta_width.val*p.l.val+
      32*p.eta_width.val*p.k.val+416*p.k.val := by
    rw [hLen,Fips204.Params.skLen,hp.1,hp.2.1,hEta]
    ring
  unfold sk_encode
  step with copy_slice sk 0#usize rho (by scalar_tac) as ⟨s1,hL1,h1⟩
  step with copy_slice s1 32#usize key (by scalar_tac) as ⟨s2,hL2,h2⟩
  step as ⟨trSlice,htr⟩
  have hT : trSlice.length = 64 := by rw [htr]; simp
  step with copy_slice s2 64#usize trSlice (by scalar_tac) as ⟨s3,hL3,h3⟩
  have h32 : (bvals s1).take 32 = bvals rho := by
    rw [h1]
    simp only [Nat.zero_add, List.take_zero,List.nil_append]
    exact List.take_left' (by rw [bvals_length,hr])
  have h64 : (bvals s2).take 64 = bvals rho ++ bvals key := by
    calc
      _ = (bvals s1).take 32 ++ bvals key := by
        rw [h2,hkey]
        exact copied_take _ _ _ _ (by rw [bvals_length]; omega) (by rw [bvals_length,hkey])
      _ = _ := by rw [h32]
  have h128 : (bvals s3).take 128 = bvals rho ++ bvals key ++ abytes tr := by
    calc
      _ = (bvals s2).take 64 ++ bvals trSlice := by
        rw [h3,hT]
        exact copied_take _ _ _ _ (by rw [bvals_length]; omega) (by rw [bvals_length,hT])
      _ = _ := by rw [h64,htr,bvals_to_slice]
  step as ⟨stride,hStride⟩
  have hS : stride.val = 32*p.eta_width.val := hStride
  have hR : 128+stride.val*p.l.val+stride.val*p.k.val+416*p.k.val = sk.length := by
    rw [hS,hLength]
  have hZero : (0#usize).val = 0 := rfl
  have hStart : (128#usize).val = 128 := rfl
  step with encode_s1 p.l p.eta p.eta_width s s3 stride 128#usize 0#usize (by omega) (by simp)
    hwidth heta hS (by rw [hL3,hL2,hL1,← hR]; simp only [hZero,hStart,Nat.sub_zero]; omega)
    hs1 as ⟨s4,buf1,pos,hSame1,hNew1,hPos1,hBytes1⟩
  subst s4
  step with encode_s2 p.k p.eta p.eta_width s buf1 stride pos 0#usize hk (by simp)
    hwidth heta hS (by rw [hNew1,hL3,hL2,hL1,← hR,hPos1]; simp only [hZero,hStart,Nat.sub_zero]; omega) hs2
    as ⟨s5,buf2,pos2,hSame2,hNew2,hPos2,hBytes2⟩
  subst s5
  step with encode_t0 p.k s buf2 pos2 0#usize hk (by simp)
    (by rw [hNew2,hNew1,hL3,hL2,hL1,← hR,hPos2,hPos1]; simp [hZero,hStart]) ht0
    as ⟨out,hOut,hSpec⟩
  refine ⟨hOut.trans (hNew2.trans (hNew1.trans (hL3.trans (hL2.trans hL1)))),?_⟩
  rw [hSpec,hBytes2,hBytes1,h128]
  simp [Fips204.skEncode,packedTail,hEta,hp.2.2.1]


private def decodeField (sk : List Nat) (base width upper i : Nat) : Fips204.Poly :=
  Fips204.bitUnpack width upper (Fips204.block sk (base+32*width*i) (32*width))


private theorem decode_s1 (rows : Usize) (eta : U32) (width : Usize) (sk : Slice U8)
    (s : SecretPolys) (stride pos i : Usize) (base : Nat)
    (hr : rows.val ≤ 8) (he : eta.val ≤ 4) (hw : 1 ≤ width.val ∧ width.val ≤ 20)
    (hs : stride.val = 32*width.val) (hpos : pos.val = base+stride.val*i.val)
    (hi : i.val ≤ rows.val) (hLen : base+stride.val*rows.val ≤ sk.length) :
    sk_decode_loop0 rows eta width sk s stride pos i ⦃ dst stop =>
      dst.s2 = s.s2 ∧ dst.t0 = s.t0 ∧ stop.val = base+stride.val*rows.val ∧
      ∀ j < rows.val, toPoly dst.s1.val[j]! = if j < i.val then toPoly s.s1.val[j]! else
        decodeField (bvals sk) base width.val eta.val j ⦄ := by
  unfold sk_decode_loop0
  split
  · rename_i hit
    have hj : i.val < rows.val := hit
    have hRoom : stride.val * (i.val+1) ≤ stride.val*rows.val := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hRoom
    step as ⟨endPos,hEnd⟩
    step as ⟨buf,hBuf,hSize⟩
    have hBuf' : buf.length = 32*width.val := by rw [hSize,hEnd,← hs]; omega
    have hBytes : bvals buf = Fips204.block (bvals sk) (base+32*width.val*i.val) (32*width.val) := by
      simp [bvals,hBuf,List.slice,List.map_take,List.map_drop,Fips204.block,hpos,hEnd,hs]
    step as ⟨upper,hUpper⟩
    have hU : upper.val = eta.val := by rw [hUpper,cast_small _ he]
    step as ⟨poly,put,_,hPut⟩
    step with codec.bit_unpack_spec buf width upper poly hw (by rw [hU]; omega) hBuf'
      as ⟨dec,hDec⟩
    step as ⟨next,hNext⟩
    step with decode_s1 rows eta width sk {s with s1 := put dec} stride endPos next base
      hr he hw hs (by rw [hEnd,hpos,hNext,Nat.mul_succ]; omega) (by omega) hLen
      as ⟨dst,stop,h₁,h₂,hStop,hOut⟩
    refine ⟨h₁,h₂,hStop,?_⟩
    intro j hj'
    rw [hOut j hj',hPut,hNext,sampling.get_set s.s1 i dec j (by scalar_tac)]
    by_cases h : i.val = j
    · subst j
      have hu : upper.val.toNat = eta.val := by rw [hU]; simp
      simp [hDec,hu,decodeField,hBytes]
    · have heq : j < i.val+1 ↔ j < i.val := by omega
      simp [h,heq]
  · rename_i hstop
    have hI : i.val = rows.val := by scalar_tac
    simp [hI,hpos]
    omega
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

private theorem decode_s2 (rows : Usize) (eta : U32) (width : Usize) (sk : Slice U8)
    (s : SecretPolys) (stride pos i : Usize) (base : Nat)
    (hr : rows.val ≤ 8) (he : eta.val ≤ 4) (hw : 1 ≤ width.val ∧ width.val ≤ 20)
    (hs : stride.val = 32*width.val) (hpos : pos.val = base+stride.val*i.val)
    (hi : i.val ≤ rows.val) (hLen : base+stride.val*rows.val ≤ sk.length) :
    sk_decode_loop1 rows eta width sk s stride pos i ⦃ dst stop =>
      dst.s1 = s.s1 ∧ dst.t0 = s.t0 ∧ stop.val = base+stride.val*rows.val ∧
      ∀ j < rows.val, toPoly dst.s2.val[j]! = if j < i.val then toPoly s.s2.val[j]! else
        decodeField (bvals sk) base width.val eta.val j ⦄ := by
  unfold sk_decode_loop1
  split
  · rename_i hit
    have hj : i.val < rows.val := hit
    have hRoom : stride.val * (i.val+1) ≤ stride.val*rows.val := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hRoom
    step as ⟨endPos,hEnd⟩
    step as ⟨buf,hBuf,hSize⟩
    have hBuf' : buf.length = 32*width.val := by rw [hSize,hEnd,← hs]; omega
    have hBytes : bvals buf = Fips204.block (bvals sk) (base+32*width.val*i.val) (32*width.val) := by
      simp [bvals,hBuf,List.slice,List.map_take,List.map_drop,Fips204.block,hpos,hEnd,hs]
    step as ⟨upper,hUpper⟩
    have hU : upper.val = eta.val := by rw [hUpper,cast_small _ he]
    step as ⟨poly,put,_,hPut⟩
    step with codec.bit_unpack_spec buf width upper poly hw (by rw [hU]; omega) hBuf'
      as ⟨dec,hDec⟩
    step as ⟨next,hNext⟩
    step with decode_s2 rows eta width sk {s with s2 := put dec} stride endPos next base
      hr he hw hs (by rw [hEnd,hpos,hNext,Nat.mul_succ]; omega) (by omega) hLen
      as ⟨dst,stop,h₁,h₂,hStop,hOut⟩
    refine ⟨h₁,h₂,hStop,?_⟩
    intro j hj'
    rw [hOut j hj',hPut,hNext,sampling.get_set s.s2 i dec j (by scalar_tac)]
    by_cases h : i.val = j
    · subst j
      have hu : upper.val.toNat = eta.val := by rw [hU]; simp
      simp [hDec,hu,decodeField,hBytes]
    · have heq : j < i.val+1 ↔ j < i.val := by omega
      simp [h,heq]
  · rename_i hstop
    have hI : i.val = rows.val := by scalar_tac
    simp [hI,hpos]
    omega
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

private theorem decode_t0 (rows : Usize) (sk : Slice U8) (s : SecretPolys) (pos i : Usize) (base : Nat)
    (hr : rows.val ≤ 8) (hpos : pos.val = base+416*i.val)
    (hi : i.val ≤ rows.val) (hLen : base+416*rows.val ≤ sk.length) :
    sk_decode_loop2 rows sk s pos i ⦃ dst =>
      dst.s1 = s.s1 ∧ dst.s2 = s.s2 ∧ ∀ j < rows.val, toPoly dst.t0.val[j]! =
        if j < i.val then toPoly s.t0.val[j]! else decodeField (bvals sk) base 13 4096 j ⦄ := by
  unfold sk_decode_loop2
  split
  · rename_i hit
    have hj : i.val < rows.val := hit
    step as ⟨endPos,hEnd⟩
    step as ⟨buf,hBuf,hSize⟩
    have hSize' : buf.length = 32*(13#usize).val := by rw [hSize,hEnd]; scalar_tac
    have hBytes : bvals buf = Fips204.block (bvals sk) (base+416*i.val) 416 := by
      simp [bvals,hBuf,List.slice,List.map_take,List.map_drop,Fips204.block,hpos,hEnd]
    step as ⟨poly,put,_,hPut⟩
    step with codec.bit_unpack_spec buf 13#usize 4096#i32 poly (by decide) (by decide) hSize'
      as ⟨dec,hDec⟩
    step as ⟨next,hNext⟩
    step with decode_t0 rows sk {s with t0 := put dec} endPos next base hr
      (by rw [hEnd,hNext,hpos]; scalar_tac) (by omega) hLen as ⟨dst,hS1,hS2,hSpec⟩
    refine ⟨hS1,hS2,?_⟩
    intro j hj'
    rw [hSpec j hj',hPut,hNext,sampling.get_set s.t0 i dec j (by scalar_tac)]
    by_cases h : i.val = j
    · subst j
      simp [hDec,decodeField,hBytes]
    · have heq : j < i.val+1 ↔ j < i.val := by omega
      simp [h,heq]
  · rename_i hstop
    have hI : i.val = rows.val := by scalar_tac
    simp [hI]
    omega
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

/-- Algorithm 25 decodes the three polynomial vectors in a signing key. -/
theorem sk_decode_spec (p : Params) (ref : Fips204.Params) (hp : p.Matches ref)
    (sk : Slice U8) (s : SecretPolys) (hk : ref.k ≤ 8) (hl : ref.l ≤ 7)
    (heta : ref.eta ≤ 4) (hwidth : 1 ≤ ref.etaWidth ∧ ref.etaWidth ≤ 20)
    (hLen : sk.length = ref.skLen) :
    sk_decode p sk s ⦃ dst =>
      let key := Fips204.skDecode ref (bvals sk)
      (takeMapped toPoly dst.s1 ref.l).toArray = key.s1 ∧
      (takeMapped toPoly dst.s2 ref.k).toArray = key.s2 ∧
      (takeMapped toPoly dst.t0 ref.k).toArray = key.t0 ⦄ := by
  have hK : p.k.val = ref.k := hp.1
  have hL : p.l.val = ref.l := hp.2.1
  have hE : p.eta.val = ref.eta := hp.2.2.1
  have hW : p.eta_width.val = ref.etaWidth := hp.2.2.2.2.2.2.2.2.1
  have hK' : p.k.val ≤ 8 := by omega
  have hL' : p.l.val ≤ 8 := by omega
  have hE' : p.eta.val ≤ 4 := by omega
  have hW' : 1 ≤ p.eta_width.val ∧ p.eta_width.val ≤ 20 := by omega
  unfold sk_decode
  step as ⟨stride,hS⟩
  have hSize : 128+stride.val*p.l.val+stride.val*p.k.val+416*p.k.val = sk.length := by
    rw [hLen,hS,hK,hL,hW,Fips204.Params.skLen]
    ring
  have hz : (0#usize).val = 0 := rfl
  step with decode_s1 p.l p.eta p.eta_width sk s stride 128#usize 0#usize 128
    hL' hE' hW' hS (by simp [hz]) (by simp) (by omega)
    as ⟨s1,pos1,hs₂,ht₁,hPos1,hD1⟩
  step with decode_s2 p.k p.eta p.eta_width sk s1 stride pos1 0#usize (128+stride.val*p.l.val)
    hK' hE' hW' hS (by simp [hz,hPos1]) (by simp) (by omega)
    as ⟨s2,pos2,hs₁,ht₂,hPos2,hD2⟩
  step with decode_t0 p.k sk s2 pos2 0#usize (128+stride.val*p.l.val+stride.val*p.k.val)
    hK' (by simp [hz,hPos2]) (by simp) (by omega) as ⟨dst,hS1,hS2,hD3⟩
  dsimp only [Fips204.skDecode]
  rw [hS1,hS2,hs₁]
  have hStride : stride.val = 32*ref.etaWidth := by rw [hS,hW]
  refine ⟨?_,?_,?_⟩
  · rw [List.range_eq_range']
    apply vector_from_range _ _ 0 (decodeField (bvals sk) 128 ref.etaWidth ref.eta) (by omega)
    intro j hj
    simpa [hz,hW,hE] using hD1 j (by omega)
  · apply vector_from_range _ _ ref.l (decodeField (bvals sk) 128 ref.etaWidth ref.eta) hk
    intro j hj
    have hAddr : 128+stride.val*p.l.val+32*ref.etaWidth*j = 128+32*ref.etaWidth*(ref.l+j) := by
      rw [hStride,hL]
      ring
    simpa [hz,hW,hE,decodeField,hAddr] using hD2 j (by omega)
  · rw [List.range_eq_range']
    apply vector_from_range _ _ 0 (decodeField (bvals sk) (128+32*ref.etaWidth*(ref.l+ref.k)) 13 4096) hk
    intro j hj
    have hAddr : 128+stride.val*p.l.val+stride.val*p.k.val+416*j =
        128+32*ref.etaWidth*(ref.l+ref.k)+416*j := by rw [hStride,hL,hK]; ring
    rw [Nat.zero_add]
    have he := hD3 j (by omega : j < p.k.val)
    simp only [hz, Nat.not_lt_zero, ↓reduceIte, decodeField] at he
    simpa [decodeField,hAddr] using he

end qum.mldsa
