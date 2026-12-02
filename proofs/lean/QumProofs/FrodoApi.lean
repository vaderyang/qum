import QumProofs.FrodoCompare
import QumProofs.FrodoMessage
import QumProofs.FrodoNoise
import QumProofs.SlhdsaKeygen

open Aeneas Aeneas.Std Result

namespace qum.frodokem

private theorem computed (result : Result Usize) (width : Usize)
    (h : result ⦃ actual => actual.val = width.val ⦄) : result = ok width := by
  cases result with
  | ret actual =>
    rw [WP.spec_ok] at h
    rw [UScalar.eq_of_val_eq h]
  | vis error next => exact False.elim ((WP.spec_vis error next).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem pk_len : PK_LEN = ok 21520#usize := by
  apply computed
  unfold PK_LEN C1_LEN SEED_A_LEN N WIDTH
  step*

private theorem sk_len : SK_LEN = ok 43088#usize := by
  apply computed
  unfold SK_LEN SK_ST_END SK_PK_END PK_LEN C1_LEN N WIDTH SEED_A_LEN SS_LEN
  step*

private theorem ct_len : CT_LEN = ok 21696#usize := by
  apply computed
  unfold CT_LEN C2_END C1_LEN N WIDTH SALT_LEN
  step*

private theorem c1_len : C1_LEN = ok 21504#usize := by
  apply computed
  unfold C1_LEN N WIDTH
  step*

private theorem c2_end : C2_END = ok 21632#usize := by
  apply computed
  unfold C2_END C1_LEN N WIDTH
  step*

private theorem sk_pk_end : SK_PK_END = ok 21552#usize := by
  apply computed
  unfold SK_PK_END PK_LEN C1_LEN N WIDTH SEED_A_LEN SS_LEN
  step*

private theorem sk_st_end : SK_ST_END = ok 43056#usize := by
  apply computed
  unfold SK_ST_END SK_PK_END PK_LEN C1_LEN N WIDTH SEED_A_LEN SS_LEN
  step*

/-- Bad public widths preserve both outputs and the caller's scratch. -/
theorem keygen_length_error (seed : Array U8 112#usize) (pk sk : Slice U8) (work : Workspace)
    (h : pk.length ≠ 21520 ∨ sk.length ≠ 43088) :
    keygen_internal seed pk sk work = ok (.Err qum.Error.InvalidKey, pk, sk, work) := by
  rcases h with h | h
  · have ne : Slice.len pk ≠ 21520#usize := fun eq => h (congrArg UScalar.val eq)
    simp only [keygen_internal, pk_len, bind_ok, bne_iff_ne]
    rw [ite_eq_left ne]
  · have ne : Slice.len sk ≠ 43088#usize := fun eq => h (congrArg UScalar.val eq)
    simp only [keygen_internal, pk_len, sk_len, bind_ok, bne_iff_ne]
    by_cases eq : Slice.len pk = 21520#usize
    · rw [ite_eq_right (not_not_intro eq), ite_eq_left ne]
    · rw [ite_eq_left eq]

/-- Bad public widths preserve the ciphertext, shared secret and scratch. -/
theorem encaps_length_error (pk ct : Slice U8) (coins : Array U8 96#usize)
    (ss : Array U8 32#usize) (work : Workspace)
    (h : pk.length ≠ 21520 ∨ ct.length ≠ 21696) :
    encaps_internal pk coins ct ss work = ok (.Err qum.Error.InvalidKey, ct, ss, work) := by
  rcases h with h | h
  · have ne : Slice.len pk ≠ 21520#usize := fun eq => h (congrArg UScalar.val eq)
    simp only [encaps_internal, pk_len, bind_ok, bne_iff_ne]
    rw [ite_eq_left ne]
  · have ne : Slice.len ct ≠ 21696#usize := fun eq => h (congrArg UScalar.val eq)
    simp only [encaps_internal, pk_len, ct_len, bind_ok, bne_iff_ne]
    by_cases eq : Slice.len pk = 21520#usize
    · rw [ite_eq_right (not_not_intro eq), ite_eq_left ne]
    · rw [ite_eq_left eq]

/-- Bad public widths preserve the shared secret and scratch. -/
theorem decaps_length_error (sk ct : Slice U8) (ss : Array U8 32#usize) (work : Workspace)
    (h : sk.length ≠ 43088 ∨ ct.length ≠ 21696) :
    decaps_internal sk ct ss work = ok (.Err qum.Error.InvalidKey, ss, work) := by
  rcases h with h | h
  · have ne : Slice.len sk ≠ 43088#usize := fun eq => h (congrArg UScalar.val eq)
    simp only [decaps_internal, sk_len, bind_ok, bne_iff_ne]
    rw [ite_eq_left ne]
  · have ne : Slice.len ct ≠ 21696#usize := fun eq => h (congrArg UScalar.val eq)
    simp only [decaps_internal, sk_len, ct_len, bind_ok, bne_iff_ne]
    by_cases eq : Slice.len sk = 43088#usize
    · rw [ite_eq_right (not_not_intro eq), ite_eq_left ne]
    · rw [ite_eq_left eq]

private theorem slice_written (dst out input : Slice U8) (pos : Nat)
    (h : out.val = dst.val.setSlice! pos input.val) :
    bvals out = (bvals dst).setSlice! pos (bvals input) ∧ out.length = dst.length := by
  simp [bvals, Slice.length, h]

private theorem array_written {n : Usize} (dst out : Array U8 n) (input : Slice U8) (pos : Nat)
    (h : out.val = dst.val.setSlice! pos input.val) :
    abytes out = (abytes dst).setSlice! pos (bvals input) := by
  simp [abytes, bvals, h]

private theorem set_whole (buf input : List Nat) (h : input.length = buf.length) :
    buf.setSlice! 0 input = input := by
  rw [setSlice_eq _ _ _ (by omega), List.take_zero, List.nil_append, Nat.zero_add, h,
    List.drop_length, List.append_nil]

private theorem noise_clear_returns (noise : Noise) : noise_clear noise ⦃ _ => True ⦄ := by
  unfold noise_clear
  simp only [primitives.wipe_lanes, bind_ok]
  step
  simp only [primitives.wipe_bytes, bind_ok, WP.spec_ok]

private theorem derive_spec (work : Workspace) (input : Array U8 128#usize)
    (key : Array U8 32#usize) (c : Square) :
    derive work input key c ⦃ out k epp =>
      let g := Fips202.shake256 (abytes input) 96
      let random := (Fips202.shake256 (150 :: g.take 64) 43136).toArray
      matrixOf out.secret = FrodoSpec.sampleMatrix random 0 8 1344 ∧
      matrixOf out.product = FrodoSpec.sampleMatrix random 10752 8 1344 ∧
      matrixOf epp = FrodoSpec.sampleMatrix random 21504 8 8 ∧
      abytes k = g.drop 64 ⦄ := by
  let expanded := Array.repeat 96#usize 0#u8
  let g := Fips202.shake256 (abytes input) 96
  let noiseInput := 150 :: g.take 64
  unfold derive
  simp only [SEED_SE_LEN]
  step as ⟨src, hSrc⟩
  step as ⟨dst, back, hDst, hBack⟩
  have hDstLen : dst.length = 96 := by rw [Slice.length, hDst, Array.length_eq]; rfl
  step with keccak.shake256_spec src dst as ⟨hashed, hLen, hHash⟩
  have hg : abytes (back hashed) = g := by
    rw [hBack, abytes_from_slice _ _ (hLen.trans hDstLen : hashed.val.length = (96#usize).val),
      hHash, hSrc, bvals_to_slice, hDstLen]
  step as ⟨seed, hSeed, hSeedLen⟩
  have hs : bvals seed = g.take 64 := by
    rw [← hg]
    exact slhdsa.array_prefix_bytes _ _ _ (by simpa only [Array.val_to_slice] using hSeed)
  step with noise_start_stream_spec 150#u8 seed (by exact hSeedLen) as ⟨noise, hAt⟩
  have hAt' : NoiseAt (Fips202.absorb 136 31 noiseInput) 0 noise := by
    simpa only [hs] using hAt
  step as ⟨keyDst, keyBack, hKeyDst, hKeyBack⟩
  step as ⟨suffix, hSuffix, hSuffixLen⟩
  have hKeyLen : keyDst.length = 32 := by rw [Slice.length, hKeyDst, Array.length_eq]; rfl
  have hSuffixWidth : suffix.length = 32 := by
    rw [hSuffixLen, Slice.length, Array.val_to_slice, Array.length_eq]; rfl
  step with copy_bytes_spec keyDst 0#usize suffix (by scalar_tac) as ⟨copied, hCopied⟩
  have hc := copy_into key keyDst copied suffix 0 hKeyDst hCopied
  have hk : abytes (keyBack copied) = g.drop 64 := by
    rw [hKeyBack, abytes_from_slice _ _ hc.2, hc.1, set_whole _ _ (by
      rw [bvals_length, abytes_length]; exact hSuffixWidth)]
    rw [show bvals suffix = (abytes (back hashed)).drop 64 by
      simp [bvals, abytes, hSuffix, Array.val_to_slice], hg]
  step
  simp only [primitives.wipe_bytes, bind_ok]
  step with sample_matrix_spec noiseInput 43136 0 noise work.secret hAt' (by decide)
    as ⟨next, st, hNext, hSt⟩
  step with sample_matrix_spec noiseInput 43136 10752 next work.product hNext (by decide)
    as ⟨last, ep, hLast, hEp⟩
  step with sample_matrix_spec noiseInput 43136 21504 last c hLast (by decide)
    as ⟨done, epp, _, hEpp⟩
  step with noise_clear_returns done
  exact ⟨hSt, hEp, hEpp, hk⟩

private theorem reencrypt_spec (work : Workspace) (pk : Slice U8)
    (input : Array U8 128#usize) (key : Array U8 32#usize) (c : Square) (pkh u salt : List Nat)
    (hPk : pk.length = 21520) (hIn : abytes input = pkh ++ u ++ salt)
    (hPkh : pkh.length = 32) (hU : u.length = 32) :
    reencrypt work pk input key c ⦃ out _ k c' =>
      (matrixOf out.product, matrixOf c', abytes k) =
        FrodoSpec.reencrypt (bvals pk) pkh u salt ⦄ := by
  unfold reencrypt
  simp only [SEED_A_LEN, SS_LEN]
  step with derive_spec work input key c as ⟨sampled, k, epp, hSecret, hProduct, hEpp, hKey⟩
  step as ⟨seed, hSeed, hSeedLen⟩
  have hs : bvals seed = (bvals pk).take 16 := by simp [bvals, hSeed, List.slice]
  step with product_sa_matrix_spec sampled seed hSeedLen as ⟨multiplied, hSaved, hBP⟩
  step as ⟨packed, hPacked, hPackedLen⟩
  have hp : bvals packed = (bvals pk).drop 16 := by simp [bvals, hPacked]
  step with product_sb_matrix_spec multiplied.secret packed epp (by omega) as ⟨v, hV⟩
  simp only [primitives.wipe_matrix, bind_ok]
  step as ⟨endMsg, hEndMsg⟩
  have h64 : endMsg.val = 64 := by omega
  step as ⟨message, hMessage, hMessageLen⟩
  have hMsgLen : message.length = 32 := by omega
  have hu : bvals message = u := by
    rw [show bvals message = ((abytes input).drop 32).take (endMsg.val-32) by
      simp [bvals, abytes, hMessage, List.slice], h64, hIn, List.append_assoc,
      ← hPkh, List.drop_left, hPkh, show 64-32 = 32 by decide, List.take_left' hU]
  step with add_encoding_spec message v hMsgLen as ⟨coded, hC⟩
  step
  simp only [primitives.wipe_bytes, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  rw [hC, hV, hSaved, hBP, hs, hp, hu, hSecret, hProduct, hEpp, hKey, hIn]
  rfl

private theorem keygen_error_layout (ep : Rectangle) (random : _root_.Array Nat)
    (h : matrixOf ep = FrodoSpec.sampleMatrix random 10752 8 1344) :
    FrodoSpec.matrix 1344 8 (fun i j => coefficient ep ((8*i+j)/1344) ((8*i+j)%1344)) =
      FrodoSpec.sampleMatrix random 10752 1344 8 := by
  unfold FrodoSpec.sampleMatrix at h ⊢
  apply matrix_congr
  intro i hi j hj
  have hb : 8*i+j < 10752 := by omega
  have hr : (8*i+j)/1344 < 8 := by omega
  have hc : (8*i+j)%1344 < 1344 := Nat.mod_lt _ (by decide)
  rw [← matrixOf_get ep hr hc, h, matrix_get _ hr hc]
  rw [show 10752 + (8*i+j)/1344 * 1344 + (8*i+j)%1344 = 10752+i*8+j by omega]

private theorem fill_prefix2 (buf a b : List Nat) (h : a.length+b.length ≤ buf.length) :
    (buf.setSlice! 0 a).setSlice! a.length b = a ++ b ++ buf.drop (a.length+b.length) := by
  rw [setSlice_eq buf a 0 (by omega)]
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  rw [setSlice_append a _ b (by rw [List.length_drop]; omega), List.drop_drop]

private theorem assemble_sk (buf s pk st pkh : List Nat) (hbuf : buf.length = 43088)
    (hs : s.length = 32) (hpk : pk.length = 21520) (hst : st.length = 21504) (hh : pkh.length = 32) :
    (((buf.setSlice! 21552 st).setSlice! 0 s).setSlice! 32 pk).setSlice! 43056 pkh =
      s ++ pk ++ st ++ pkh := by
  rw [← hs, fill_prefix2 _ s pk (by rw [List.length_setSlice!]; omega),
    show s.length+pk.length = 21552 by omega, setSlice_eq buf st 21552 (by omega),
    show 21552+st.length = 43056 by omega, List.append_assoc (buf.take 21552),
    List.drop_left' (show (buf.take 21552).length = 21552 by simp [List.length_take, hbuf])]
  have h : (s ++ pk ++ st).length = 43056 := by simp [hs, hpk, hst]
  have he : (buf.drop 43056).length = pkh.length := by simp [hbuf, hh]
  have hw := setSlice_append (s ++ pk ++ st) (buf.drop 43056) pkh (by omega)
  rw [h] at hw
  rw [show s ++ pk ++ (st ++ buf.drop 43056) = (s ++ pk ++ st) ++ buf.drop 43056 by
    simp only [List.append_assoc], hw, ← he, List.drop_length, List.append_nil]

/-- The deterministic implementation returns the complete public and
    expanded secret key encodings of the executable specification. -/
theorem keygen_internal_spec (seed : Array U8 112#usize) (pk sk : Slice U8) (work : Workspace)
    (hPk : pk.length = 21520) (hSk : sk.length = 43088) :
    keygen_internal seed pk sk work ⦃ status pk' sk' _ =>
      status = .Ok () ∧ (bvals pk', bvals sk') = FrodoSpec.keygen (abytes seed) ⦄ := by
  have hPk' : pk.len = 21520#usize := UScalar.eq_of_val_eq hPk
  have hSk' : sk.len = 43088#usize := UScalar.eq_of_val_eq hSk
  simp only [keygen_internal, pk_len, sk_len, hPk', hSk', bind_ok, bne_self_eq_false,
    Bool.false_eq_true, ite_false, SS_LEN, SEED_A_LEN, SEED_SE_LEN, sk_pk_end, sk_st_end]
  step as ⟨start, hStart⟩
  have h96 : start.val = 96 := by omega
  step as ⟨z, hZ, _⟩
  have hz : bvals z = (abytes seed).drop 96 := by simp [bvals, hZ, Array.val_to_slice, abytes, h96]
  step as ⟨dst, putSeed, _, hDst, hPutSeed⟩
  step with keccak.shake256_spec z dst as ⟨seedA, hSeedALen, hSeedA⟩
  have hPk1 := slice_written pk (putSeed seedA) seedA 0 (hPutSeed seedA)
  step
  simp only [primitives.declassify, bind_ok]
  step as ⟨seedSE, hSeedSE, hSeedSELen⟩
  have hSeedSE' : bvals seedSE = ((abytes seed).drop 32).take 64 := by
    simp [bvals, hSeedSE, abytes, List.slice, h96]
  step with noise_start_stream_spec 95#u8 seedSE (by omega) as ⟨noise, hAt⟩
  let msg := 95 :: ((abytes seed).drop 32).take 64
  let random := (Fips202.shake256 msg 43008).toArray
  have hAt' : NoiseAt (Fips202.absorb 136 31 msg) 0 noise := by simpa only [hSeedSE'] using hAt
  step with sample_matrix_spec msg 43008 0 noise work.secret hAt' (by decide)
    as ⟨next, sTranspose, hNext, hST⟩
  step with sample_matrix_spec msg 43008 10752 next work.product hNext (by decide)
    as ⟨done, e, _, hE⟩
  step with noise_clear_returns done
  have hError := keygen_error_layout e random hE
  step as ⟨stDst, putSt, _, hStDst, hPutSt⟩
  step with pack_bytes_spec true sTranspose stDst (by exact hStDst) as ⟨st, hStLen, hSt⟩
  have hSk1 := slice_written sk (putSt st) st 21552 (by rw [hPutSt, Slice.setSlice!_val])
  step as ⟨left, right, combine, hLeft, hRight, hLeftVal, _, hCombine⟩
  have hA : bvals left = Fips202.shake256 ((abytes seed).drop 96) 16 := by
    have hLenA : (bvals seedA).length = 16 := by rw [bvals_length, hSeedALen]; exact hDst
    have hv : bvals left = bvals seedA := by
      rw [show bvals left = (bvals (putSeed seedA)).take 16 by simp [bvals, hLeftVal],
        hPk1.1, setSlice_eq (bvals pk) (bvals seedA) 0 (by rw [bvals_length pk, hPk, hLenA]; decide),
        List.take_zero, List.nil_append, Nat.zero_add, List.take_left' hLenA]
    rw [hv, hSeedA, hz, hDst]
  step with product_as_bytes_spec {work with secret := sTranspose, product := e} left right
    hLeft (by omega) as ⟨_, packed, hPackedLen, hPacked⟩
  simp only [primitives.wipe_matrix, bind_ok]
  let pkOut := combine (left, packed)
  have hCombined := hCombine left packed hLeft (by omega)
  have hKey : pkOut.length = 21520 := hCombined.2.trans (hPk1.2.trans hPk)
  have hPkOut : bvals pkOut = bvals left ++ bvals packed := by
    simp [pkOut, bvals, hCombined.1]
  have hSeedBound : (32#usize).val ≤ seed.to_slice.length := by
    rw [Slice.length, Array.val_to_slice, Array.length_eq]
    decide
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := 32#usize } seed.to_slice hSeedBound as ⟨fallback, hFallback, hFallbackLen⟩
  have hS := slhdsa.array_prefix_bytes seed fallback 32 (by simpa only [Array.val_to_slice] using hFallback)
  step with copy_bytes_spec (putSt st) 0#usize fallback (by scalar_tac) as ⟨sk2, hSk2⟩
  have hw2 := slice_written (putSt st) sk2 fallback 0 hSk2
  step with copy_bytes_spec sk2 32#usize pkOut (by scalar_tac) as ⟨sk3, hSk3⟩
  have hw3 := slice_written sk2 sk3 pkOut 32 hSk3
  have hSk3Len : sk3.length = 43088 := hw3.2.trans (hw2.2.trans (hSk1.2.trans hSk))
  step as ⟨hashDst, putHash, _, hHashDst, hPutHash⟩
  have hHashDst' : hashDst.length = 32 := by omega
  step with keccak.shake256_spec pkOut hashDst as ⟨pkh, hPkhLen, hPkh⟩
  have hSkOut := slice_written sk3 (putHash pkh) pkh 43056 (hPutHash pkh)
  have hSkOut' : bvals (putHash pkh) = bvals fallback ++ bvals pkOut ++ bvals st ++ bvals pkh := by
    rw [hSkOut.1, hw3.1, hw2.1, hSk1.1]
    apply assemble_sk <;> simp only [bvals_length, hSk, hFallbackLen, hKey,
      hStLen, hStDst, hPkhLen, hHashDst']
  change (bvals pkOut, bvals (putHash pkh)) = _
  rw [hSkOut', hS, hPkh, hHashDst', hPkOut, hPacked, hSt, hA]
  change (_, _) = FrodoSpec.keygen (abytes seed)
  simp only [hST, hError, FrodoSpec.keygen, FrodoSpec.n, FrodoSpec.width, random, msg]

/-- Encapsulation writes the exact two packed matrices, salt and shared secret. -/
theorem encaps_internal_spec (pk : Slice U8) (coins : Array U8 96#usize) (ct : Slice U8)
    (ss : Array U8 32#usize) (work : Workspace)
    (hPk : pk.length = 21520) (hCt : ct.length = 21696) :
    encaps_internal pk coins ct ss work ⦃ status ct' ss' _ =>
      status = .Ok () ∧ (bvals ct', abytes ss') = FrodoSpec.encaps (bvals pk) (abytes coins) ⦄ := by
  have hPk' : pk.len = 21520#usize := UScalar.eq_of_val_eq hPk
  have hCt' : ct.len = 21696#usize := UScalar.eq_of_val_eq hCt
  simp only [encaps_internal, pk_len, ct_len, hPk', hCt', bind_ok, bne_self_eq_false,
    Bool.false_eq_true, ite_false, SS_LEN, c1_len, c2_end]
  let input := Array.repeat 128#usize 0#u8
  let u := (abytes coins).take 32
  let salt := (abytes coins).drop 32
  step as ⟨hashDst, putHash, _, hHashDst, hPutHash⟩
  step with keccak.shake256_spec pk hashDst as ⟨pkh, hPkhLen, hPkh⟩
  have hInput1 := array_written input (putHash pkh) pkh 0 (hPutHash pkh)
  step as ⟨dst, putInput, hDst, hPutInput⟩
  step as ⟨coinsSrc, hCoins⟩
  have hCoinsLen : coinsSrc.length = 96 := by rw [hCoins, Slice.length, Array.val_to_slice, Array.length_eq]; rfl
  have hDstLen : dst.length = 128 := by rw [Slice.length, hDst, Array.length_eq]; rfl
  step with copy_bytes_spec dst 32#usize coinsSrc (by scalar_tac) as ⟨copied, hCopied⟩
  have hw := copy_into (putHash pkh) dst copied coinsSrc 32 hDst hCopied
  have hh : (bvals pkh).length = 32 := by rw [bvals_length, hPkhLen, hHashDst]
  have hu : u.length = 32 := by simp [u, abytes_length]
  have hIn : abytes (putInput copied) = bvals pkh ++ u ++ salt := by
    rw [hPutInput, abytes_from_slice _ _ hw.2, hw.1, hInput1, hCoins, bvals_to_slice, ← hh, fill2]
    · simp [u, salt]
    · rw [abytes_length, hh, abytes_length]; rfl
  step with reencrypt_spec work pk (putInput copied) _ _ (bvals pkh) u salt hPk hIn hh hu
    as ⟨w, _, key, c, he⟩
  step as ⟨bDst, putB, _, hBDst, hPutB⟩
  step with pack_bytes_spec false w.product bDst hBDst as ⟨bPacked, hBLen, hB⟩
  simp only [primitives.wipe_matrix, bind_ok]
  have hCt1 := slice_written ct (putB bPacked) bPacked 0 (hPutB bPacked)
  step as ⟨cDst, putC, _, hCDst, hPutC⟩
  step with pack_bytes_spec false c cDst hCDst as ⟨cPacked, hCLen, hC⟩
  have hCt2 := slice_written (putB bPacked) (putC cPacked) cPacked 21504
    (by rw [hPutC, Slice.setSlice!_val])
  step as ⟨saltSrc, hSalt, hSaltLen⟩
  have hSaltVal : bvals saltSrc = salt := by simp [bvals, hSalt, Array.val_to_slice, abytes, salt]
  step with copy_bytes_spec (putC cPacked) 21632#usize saltSrc (by scalar_tac) as ⟨out, hOut⟩
  have hCt3 := slice_written (putC cPacked) out saltSrc 21632 hOut
  have hSerialized : bvals out = bvals bPacked ++ bvals cPacked ++ bvals saltSrc := by
    rw [hCt3.1, hCt2.1, hCt1.1]
    have hb : (bvals bPacked).length = 21504 := by rw [bvals_length, hBLen]; exact hBDst
    have hc : (bvals cPacked).length = 128 := by rw [bvals_length, hCLen]; exact hCDst
    rw [← hb, show (21632 : Nat) = (bvals bPacked).length + (bvals cPacked).length by omega]
    apply slhdsa.fill3
    rw [bvals_length, hCt, hb, hc, bvals_length, hSaltLen, ← hCoins, hCoinsLen]
  simp only [primitives.declassify, bind_ok]
  step as ⟨keySrc, hKeySrc⟩
  step with keccak.shake256_two_parts_spec out keySrc ss as ⟨secret, hSecret⟩
  simp only [primitives.wipe32, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨trivial, ?_⟩
  rw [hSecret, hKeySrc, bvals_to_slice, hSerialized, hB, hC, hSaltVal]
  have hPkh' : bvals pkh = Fips202.shake256 (bvals pk) 32 := hPkh.trans (by rw [hHashDst])
  unfold FrodoSpec.encaps
  change (_, _) = (let (bp, cp, k) :=
      FrodoSpec.reencrypt (bvals pk) (Fips202.shake256 (bvals pk) 32) u salt
    let ciphertext := FrodoSpec.pack false bp ++ FrodoSpec.pack false cp ++ salt
    (ciphertext, Fips202.shake256 (ciphertext ++ k) 32))
  rw [← hPkh', ← he]

/-- Decapsulation refines the executable specification on every correctly
    sized input, including both re-encryption comparison outcomes. -/
theorem decaps_internal_spec (sk ct : Slice U8) (ss : Array U8 32#usize) (work : Workspace)
    (hSk : sk.length = 43088) (hCt : ct.length = 21696) :
    decaps_internal sk ct ss work ⦃ status ss' _ =>
      status = .Ok () ∧ abytes ss' = FrodoSpec.decaps (bvals sk) (bvals ct) ⦄ := by
  have hSk' : sk.len = 43088#usize := UScalar.eq_of_val_eq hSk
  have hCt' : ct.len = 21696#usize := UScalar.eq_of_val_eq hCt
  simp only [decaps_internal, sk_len, ct_len, hSk', hCt', bind_ok, bne_self_eq_false,
    Bool.false_eq_true, ite_false, SS_LEN, sk_pk_end, sk_st_end, c2_end]
  let input := Array.repeat 128#usize 0#u8
  let empty := Array.repeat 8#usize (Array.repeat 8#usize 0#u16)
  step as ⟨st, hSt, hStLen⟩
  have hStVal : bvals st = ((bvals sk).drop 21552).take 21504 := by simp [bvals, hSt, List.slice]
  step with recover_product_matrix_spec work st ct empty (by omega) (by omega)
    as ⟨w, recovered, hRecovered⟩
  step as ⟨dst, putPkh, hDst, hPutPkh⟩
  step as ⟨pkh, hPkh, hPkhLen⟩
  have hPkhVal : bvals pkh = (bvals sk).drop 43056 := by simp [bvals, hPkh]
  have hDstLen : dst.length = 128 := by rw [Slice.length, hDst, Array.length_eq]; rfl
  step with copy_bytes_spec dst 0#usize pkh (by scalar_tac) as ⟨copiedPkh, hCopiedPkh⟩
  have hw1 := copy_into input dst copiedPkh pkh 0 hDst hCopiedPkh
  have hInput1 : abytes (putPkh copiedPkh) = (abytes input).setSlice! 0 (bvals pkh) := by
    rw [hPutPkh, abytes_from_slice _ _ hw1.2, hw1.1]
  step as ⟨endMsg, hEndMsg⟩
  have h64 : endMsg.val = 64 := by omega
  step as ⟨msgDst, putMsg, _, hMsgDst, hPutMsg⟩
  step with decode_spec recovered msgDst (by omega) as ⟨u, hU⟩
  change bvals u = FrodoSpec.decode (matrixOf recovered) at hU
  have hULen : (bvals u).length = 32 := by
    rw [hU, FrodoSpec.decode, List.length_map, List.length_range]
  simp only [primitives.wipe_matrix, bind_ok]
  have hInput2 := array_written (putPkh copiedPkh) (putMsg u) u 32 (hPutMsg u)
  step as ⟨saltDst, putSalt, hSaltDst, hPutSalt⟩
  step as ⟨saltSrc, hSaltSrc, hSaltLen⟩
  have hSaltVal : bvals saltSrc = (bvals ct).drop 21632 := by simp [bvals, hSaltSrc]
  have hSaltDstLen : saltDst.length = 128 := by rw [Slice.length, hSaltDst, Array.length_eq]; rfl
  step with copy_bytes_spec saltDst endMsg saltSrc (by omega) as ⟨copiedSalt, hCopiedSalt⟩
  have hw3 := copy_into (putMsg u) saltDst copiedSalt saltSrc endMsg.val hSaltDst hCopiedSalt
  have hPkhLen' : (bvals pkh).length = 32 := by rw [bvals_length]; omega
  have hIn : abytes (putSalt copiedSalt) = bvals pkh ++ bvals u ++ bvals saltSrc := by
    rw [hPutSalt, abytes_from_slice _ _ hw3.2, hw3.1, hInput2, hInput1, h64, ← hPkhLen',
      show (64 : Nat) = (bvals pkh).length + (bvals u).length by omega]
    apply slhdsa.fill3
    rw [abytes_length, hPkhLen', hULen, bvals_length, hSaltLen, hCt]
    rfl
  step as ⟨pk, hPkVal, hPkLen⟩
  have hp : bvals pk = ((bvals sk).drop 32).take 21520 := by simp [bvals, hPkVal, List.slice]
  step with reencrypt_spec w pk (putSalt copiedSalt) _ _ (bvals pkh) (bvals u) (bvals saltSrc)
    hPkLen hIn hPkhLen' hULen as ⟨out, _, cand, c, he⟩
  step as ⟨fallback, hFallback, hFallbackLen⟩
  have hf : bvals fallback = (bvals sk).take 32 := by simp [bvals, hFallback, List.slice]
  step with select_key_bytes_spec ct out.product c cand fallback (by omega) hFallbackLen
    as ⟨key, hKey⟩
  simp only [primitives.wipe32, bind_ok]
  step as ⟨keySrc, hKeySrc⟩
  step with keccak.shake256_two_parts_spec ct keySrc ss as ⟨secret, hSecret⟩
  have hSpec : FrodoSpec.decaps (bvals sk) (bvals ct) =
      (let (bp, cp, k) := FrodoSpec.reencrypt (bvals pk) (bvals pkh) (bvals u) (bvals saltSrc)
       let b := FrodoSpec.unpack false 8 1344 ((bvals ct).take 21504)
       let c := FrodoSpec.unpack false 8 8 (((bvals ct).drop 21504).take 128)
       let selected := if b == bp && c == cp then k else bvals fallback
       Fips202.shake256 (bvals ct ++ selected) 32) := by
    rw [hp, hPkhVal, hU, hRecovered, hStVal, hSaltVal, hf]
    rfl
  rw [hSecret, hKeySrc, bvals_to_slice, hKey, hSpec, ← he]

end qum.frodokem
