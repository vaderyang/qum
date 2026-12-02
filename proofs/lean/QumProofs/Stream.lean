import QumProofs.XWing
import QumProofs.StreamSpec
open Aeneas Aeneas.Std Result

/-!
# The QUM file format (src/format.rs)

`AeadOK A` states that the Rust ChaCha20-Poly1305 calls compute the AEAD `A`.
Together with `PrimsOK P` and `XPrimsOK X`, the in-memory `encrypt_bytes_derand`
and `decrypt_bytes` equal `Spec.encryptFile` and `Spec.decryptFile`. Two
properties of the format itself are proved on the specification: distinct
chunks get distinct nonces, and decryption inverts encryption whenever the
AEAD and X-Wing are correct.
-/

namespace Spec

/-! ## Nonces are unique -/

theorem be64_inj (i j : Nat) (h : be64 i = be64 j) : i % 2 ^ 64 = j % 2 ^ 64 := by
  simp only [be64, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- Two chunks get the same nonce only if they have the same number (mod 2⁶⁴)
    and the same last flag. -/
theorem nonce_inj (i j : Nat) (b c : Bool) (h : nonce i b = nonce j c) :
    i % 2 ^ 64 = j % 2 ^ 64 ∧ b = c := by
  have hl : ∀ k, (be64 k).length = 8 := fun k => by simp [be64]
  unfold nonce at h
  have h' := List.append_inj h (by simp [hl])
  refine ⟨be64_inj i j (List.append_inj_right h'.1 rfl), ?_⟩
  have := h'.2
  cases b <;> cases c <;> simp_all

/-! ## Decryption inverts encryption -/

/-- AEAD correctness: Open inverts Seal, and Seal adds a 16-byte tag. -/
structure AeadCorrect (A : AeadPrims) : Prop where
  open_seal : ∀ k n a m, A.Open k n a (A.Seal k n a m) = some m
  seal_len : ∀ k n a m, (A.Seal k n a m).length = m.length + 16

theorem openChunks_sealChunks (A : AeadPrims) (hA : AeadCorrect A) (key aad : List Nat) :
    ∀ (i : Nat) (pt : List Nat), openChunks A key aad i (sealChunks A key aad i pt) = some pt := by
  suffices H : ∀ n i (pt : List Nat), pt.length = n →
      openChunks A key aad i (sealChunks A key aad i pt) = some pt from fun i pt => H _ i pt rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i pt hn
    by_cases hp : pt.length < chunkLen
    · rw [sealChunks, if_pos hp, openChunks, if_neg (by rw [hA.seal_len]; simp [tagLen]),
        if_pos (by rw [hA.seal_len]; simp [chunkLen, tagLen] at hp ⊢; omega), hA.open_seal]
    · have hs := hA.seal_len key (nonce i false) aad (pt.take chunkLen)
      have ht : (pt.take chunkLen).length = chunkLen := by simp [chunkLen] at hp ⊢; omega
      rw [ht] at hs
      rw [sealChunks, if_neg hp, openChunks,
        if_neg (by simp only [List.length_append, hs, tagLen]; omega),
        if_neg (by simp only [List.length_append, hs, tagLen]; omega),
        List.take_append_of_le_length (by rw [hs]; simp [tagLen]),
        List.take_of_length_le (by rw [hs]; simp [tagLen]),
        hA.open_seal, List.drop_append_of_le_length (by rw [hs]; simp [tagLen]),
        List.drop_of_length_le (by rw [hs]; simp [tagLen]),
        List.nil_append, ih _ (by simp [chunkLen] at hp ⊢; omega) _ _ rfl]
      simp

/-- Round trip: if the AEAD is correct and X-Wing decapsulation recovers the
    encapsulated secret, decrypting an encryption of `pt` gives `pt`. -/
theorem decryptFile_encryptFile (P : Prims) (X : XPrims) (A : AeadPrims) (hA : AeadCorrect A)
    (sk eseed pt c : List Nat)
    (hkem : ∀ ss enc, encapsulateDerand P X (publicKey P X sk) eseed = some (ss, enc) →
      decapsulate P X sk enc = some ss ∧ enc.length = 1120)
    (hc : encryptFile P X A (publicKey P X sk) eseed pt = .ok c) :
    decryptFile P X A sk c = .ok pt := by
  unfold encryptFile at hc
  split at hc
  · cases hc
  · rename_i ss enc he
    obtain ⟨hd, hl⟩ := hkem ss enc he
    cases hc
    have hm : magic.length = 4 := rfl
    unfold decryptFile
    rw [if_neg (by simp [headerLen, hl, hm, magic])]
    have e1 : chunk (magic ++ enc ++ sealChunks A (payloadKey P ss) (P.H (magic ++ enc)) 0 pt) 4 1120 = enc := by
      simp [chunk, magic, List.take_of_length_le, hl]
    have e2 : (magic ++ enc ++ sealChunks A (payloadKey P ss) (P.H (magic ++ enc)) 0 pt).take headerLen =
        magic ++ enc := by
      simp [headerLen, magic, hl]
    have e3 : (magic ++ enc ++ sealChunks A (payloadKey P ss) (P.H (magic ++ enc)) 0 pt).drop headerLen =
        sealChunks A (payloadKey P ss) (P.H (magic ++ enc)) 0 pt := by
      simp [headerLen, magic, hl]
    simp only [e1, hd, e2, e3, openChunks_sealChunks A hA]

end Spec

namespace qum

/-- The byte values of a Rust `Vec<u8>`. -/
def vbytes (v : alloc.vec.Vec U8) : List Nat := v.val.map (·.val)

/-- What the Rust ChaCha20-Poly1305 calls are assumed to compute (on the chunk
    sizes the format uses), and two properties of ChaCha20-Poly1305 itself:
    the ciphertext is the message plus a 16-byte tag. -/
structure AeadOK (A : Spec.AeadPrims) : Prop where
  seal_ok : ∀ k n (a : Array U8 32#usize) (m : Slice U8), m.val.length ≤ 65536 → chacha.aead_seal k n a.to_slice m ⦃ v =>
    vbytes v = A.Seal (abytes k) (abytes n) (abytes a) (bvals m) ⦄
  open_ok : ∀ k n (a : Array U8 32#usize) (c : Slice U8), c.val.length ≤ 65552 → chacha.aead_open k n a.to_slice c ⦃ o =>
    o.map vbytes = A.Open (abytes k) (abytes n) (abytes a) (bvals c) ⦄
  seal_len : ∀ k n a m, (A.Seal k n a m).length = m.length + 16
  open_len : ∀ k n a c m, A.Open k n a c = some m → m.length + 16 = c.length

/-! ## Helpers -/

@[step] theorem wipe_vec_spec (x : alloc.vec.Vec U8) : primitives.wipe_vec x ⦃ _ => True ⦄ := by
  simp [primitives.wipe_vec]

theorem extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => vbytes v' = vbytes v ++ bvals s ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos (by simpa [alloc.vec.Vec.length, alloc.vec.Vec.val, Slice.length] using h)]
  step*
  simp [vbytes, bvals, s'_post]

theorem abytes_key_label : abytes format.KEY_LABEL = Spec.keyLabel := by
  simp [abytes, format.KEY_LABEL, Spec.keyLabel]

theorem abytes_magic : abytes format.MAGIC = Spec.magic := by
  simp [abytes, format.MAGIC, Spec.magic]

/-- key = SHA3-256("QUM-v1 payload key" ‖ ss). -/
@[step]
theorem payload_key_spec (P : Spec.Prims) (hP : PrimsOK P) (ss : Array U8 32#usize) :
    format.payload_key ss ⦃ key => abytes key = Spec.payloadKey P (abytes ss) ⦄ := by
  unfold format.payload_key
  step*
  step with hP.h s6 as ⟨key, hkey⟩
  step*
  have hb := copy_fresh2 s s2 s3 s5 s1 s4 s_post s2_post
    (by rw [s3_post, to_slice_mut_back_post])
    (by rw [s5_post, s1_post, Array.val_to_slice, len_arr]; rfl)
    (by rw [s1_post, s4_post, Array.val_to_slice, Array.val_to_slice, len_arr, len_arr]; rfl)
  rw [hkey, s6_post, bvals_to_slice, to_slice_mut_back1_post, to_slice_mut_back_post, hb, s1_post,
    s4_post, bvals_to_slice, bvals_to_slice, abytes_key_label]
  rfl

/-- header = MAGIC ‖ enc. -/
@[step]
theorem make_header_spec (enc : Array U8 1120#usize) :
    format.make_header enc ⦃ hd => abytes hd = Spec.magic ++ abytes enc ⦄ := by
  unfold format.make_header
  step*
  rw [to_slice_mut_back1_post, to_slice_mut_back_post, copy_fresh2 s s2 s3 s5 s1 s4 s_post s2_post
    (by rw [s3_post, to_slice_mut_back_post])
    (by rw [s5_post, s1_post, Array.val_to_slice, len_arr]; rfl)
    (by rw [s1_post, s4_post, Array.val_to_slice, Array.val_to_slice, len_arr, len_arr]; rfl),
    s1_post, s4_post, bvals_to_slice, bvals_to_slice, abytes_magic]

theorem abytes_set {n : Usize} (a : Array U8 n) (i : Usize) (x : U8) :
    abytes (a.set i x) = (abytes a).set i.val x.val := by
  simp [abytes, List.map_set]

theorem abytes_get! {n : Usize} (a : Array U8 n) (j : Nat) (h : j < n.val) :
    (abytes a)[j]! = (a.val[j]'(by rw [len_arr]; exact h)).val := by
  simp [abytes, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show j < a.val.length by rw [len_arr]; exact h)]

theorem nonce_loop_spec (counter : U64) (n : Array U8 12#usize) (k : U32) (hk : k.val ≤ 8) :
    format.nonce_loop counter n k ⦃ r => ∀ j < 12, (abytes r)[j]! =
      if 3 + k.val ≤ j ∧ j < 11 then counter.val / 256 ^ (10 - j) % 256 else (abytes n)[j]! ⦄ := by
  unfold format.nonce_loop
  split
  · rename_i hlt
    have hk' : k.val < 8 := by scalar_tac
    step*
    rename_i j _
    have hj : j < 12 := by assumption
    rw [r_post j hj, a_post, abytes_set, getElem!_set']
    have hi3 : i3.val = k.val := by rw [i3_post]; scalar_tac
    have hi4 : i4.val = 3 + k.val := by rw [i4_post, hi3]
    have hb : i5.val = counter.val / 256 ^ (7 - k.val) % 256 := by
      rw [i5_post, UScalar.cast_val_eq, i2_post, i1_post, i_post, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ (56 - 8 * k.val) = 256 ^ (7 - k.val) by
          rw [show 56 - 8 * k.val = 8 * (7 - k.val) by omega, pow_mul]; norm_num]
      rfl
    by_cases e : j = 3 + k.val
    · subst e
      rw [if_neg (by rw [k1_post]; omega), if_pos ⟨hi4.symm, by rw [hi4]; simp [abytes]; omega⟩,
        if_pos ⟨le_refl _, by omega⟩, hb, show 10 - (3 + k.val) = 7 - k.val by omega]
    · simp only [show ¬(j = i4.val) by omega, false_and, if_false]
      by_cases e2 : 3 + k.val + 1 ≤ j ∧ j < 11
      · rw [if_pos (by rw [k1_post]; omega), if_pos (by omega)]
      · rw [if_neg (by rw [k1_post]; omega), if_neg (by omega)]
  · simp only [WP.spec_ok]
    intro j hj
    rw [if_neg (by scalar_tac)]
termination_by 8 - k.val
decreasing_by scalar_decr_tac

/-- nonce_i = 0x000000 ‖ u64_be(i) ‖ last_flag. -/
@[step]
theorem nonce_spec (counter : U64) (last : Bool) :
    format.nonce counter last ⦃ n => abytes n = Spec.nonce counter.val last ⦄ := by
  unfold format.nonce
  step with nonce_loop_spec counter _ 0#u32 (by simp) as ⟨n1, hn1⟩
  cases last <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> step* <;>
  · apply List.ext_getElem! (by simp [abytes, Spec.nonce, Spec.be64])
    intro j
    by_cases hj : j < 12
    · rw [n_post, abytes_set, getElem!_set']
      have := hn1 j hj
      interval_cases j <;> simp_all [abytes_repeat, Spec.nonce, Spec.be64, abytes] <;> rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_none (by simp [abytes]; omega),
        List.getElem?_eq_none (by simp [Spec.nonce, Spec.be64]; omega)]

/-! ## Chunks -/

@[step] theorem CHUNK_LEN_spec : format.CHUNK_LEN ⦃ x => x.val = 65536 ⦄ := by
  unfold format.CHUNK_LEN; step*
@[step] theorem HEADER_LEN_spec : format.HEADER_LEN ⦃ x => x.val = 1124 ⦄ := by
  unfold format.HEADER_LEN; step*
theorem TAG_LEN_val : format.TAG_LEN.val = 16 := by simp [format.TAG_LEN]

theorem bvals_deref (v : alloc.vec.Vec U8) : bvals (alloc.vec.Vec.deref v) = vbytes v := by
  simp [bvals, vbytes, alloc.vec.Vec.deref]

theorem deref_len (v : alloc.vec.Vec U8) : (alloc.vec.Vec.deref v).val.length = v.val.length := by
  simp [alloc.vec.Vec.deref]

/-- Chunk `counter`: Seal(key, nonce(counter, last), aad, msg). -/
@[step]
theorem seal_chunk_spec (A : Spec.AeadPrims) (hA : AeadOK A) (key aad : Array U8 32#usize) (counter : U64)
    (last : Bool) (msg : Slice U8) (hm : msg.val.length ≤ 65536) :
    format.seal_chunk key aad counter last msg ⦃ v =>
      vbytes v = A.Seal (abytes key) (Spec.nonce counter.val last) (abytes aad) (bvals msg) ⦄ := by
  unfold format.seal_chunk
  simp only [lift, bind_ok]
  step*
  step with hA.seal_ok key a aad msg hm as ⟨v, hv⟩
  rw [hv, a_post]

@[step]
theorem open_chunk_spec (A : Spec.AeadPrims) (hA : AeadOK A) (key aad : Array U8 32#usize) (counter : U64)
    (last : Bool) (c : Slice U8) (hc : c.val.length ≤ 65552) :
    format.open_chunk key aad counter last c ⦃ o =>
      o.map vbytes = A.Open (abytes key) (Spec.nonce counter.val last) (abytes aad) (bvals c) ⦄ := by
  unfold format.open_chunk
  simp only [lift, bind_ok]
  step*
  step with hA.open_ok key a aad c hc as ⟨o, ho⟩
  rw [ho, a_post]

/-- The payload length for an L-byte plaintext. -/
def sealLen (L : Nat) : Nat := L + 16 * (L / 65536 + 1)

theorem sealChunks_length (A : Spec.AeadPrims) (hA : AeadOK A) (k a : List Nat) :
    ∀ (i : Nat) (L : List Nat), (Spec.sealChunks A k a i L).length = sealLen L.length := by
  suffices H : ∀ n i (L : List Nat), L.length = n → (Spec.sealChunks A k a i L).length = sealLen n from
    fun i L => H _ i L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i L hn
    rw [Spec.sealChunks]
    split
    · rename_i h; rw [hA.seal_len, sealLen, hn]; simp [Spec.chunkLen] at h; omega
    · rename_i h
      simp only [Spec.chunkLen] at h
      rw [List.length_append, hA.seal_len, ih (n - 65536) (by omega) _ _ (by simp [hn, Spec.chunkLen])]
      simp only [List.length_take, sealLen, Spec.chunkLen, hn]; omega

theorem enc_loop_done (pt : Slice U8) (key aad : Array U8 32#usize) (out : alloc.vec.Vec U8) (off : Usize)
    (counter : U64) : format.encrypt_bytes_derand_loop pt key aad out off counter true = ok out := by
  unfold format.encrypt_bytes_derand_loop; rfl

theorem enc_loop_spec (A : Spec.AeadPrims) (hA : AeadOK A) (pt : Slice U8) (key aad : Array U8 32#usize)
    (out : alloc.vec.Vec U8) (off : Usize) (counter : U64)
    (hoff : off.val ≤ pt.val.length) (hc : counter.val * 65536 = off.val)
    (hb : out.val.length + sealLen (pt.val.length - off.val) ≤ Usize.max) :
    format.encrypt_bytes_derand_loop pt key aad out off counter false ⦃ r =>
      vbytes r = vbytes out ++
        Spec.sealChunks A (abytes key) (abytes aad) counter.val ((bvals pt).drop off.val) ⦄ := by
  unfold format.encrypt_bytes_derand_loop
  simp only [Bool.false_eq_true, ite_false]
  step*
  have hlen : pt.len.val = pt.val.length := by simp [Slice.len]
  have hdrop : ((bvals pt).drop off.val).length = rest.val := by
    rw [List.length_drop, bvals_length, rest_post, hlen]
  have hs_eq : ∀ (s : Slice U8) (e : Usize), s.val = List.slice off.val e.val pt.val → e.val = off.val + (e.val - off.val) →
      bvals s = ((bvals pt).drop off.val).take (e.val - off.val) := by
    intro s e h _; rw [bvals_slice_s pt s _ _ h]; rfl
  by_cases hr : rest < i1
  · have hr' : rest.val < 65536 := by rw [← i1_post]; exact hr
    simp only [hr, ite_true]
    step*
    have hct : (vbytes ct).length = rest.val + 16 := by
      rw [ct_post, hA.seal_len, bvals_length]
      show s.length + 16 = _
      rw [s_post1, i2_post]; omega
    step with extend_spec out (alloc.vec.Vec.deref ct)
      (by rw [deref_len]; have := hct; simp only [vbytes, List.length_map] at this; rw [this]
          simp only [sealLen] at hb; rw [rest_post, hlen] at hr'; rw [rest_post, hlen]; omega) as ⟨out1, hout1⟩
    simp only [hr, ite_true, enc_loop_done, WP.spec_ok]
    rw [hout1, bvals_deref, ct_post, Spec.sealChunks, if_pos (by rw [hdrop]; exact hr'),
      hs_eq s i2 s_post (by rw [i2_post]; omega), i2_post, Nat.add_sub_cancel_left,
      List.take_of_length_le (by rw [hdrop]), decide_eq_true hr]
  · have hr' : 65536 ≤ rest.val := by rw [← i1_post]; scalar_tac
    simp only [hr, ite_false]
    step*
    case hm => show s.length ≤ 65536; rw [s_post1, i2_post, i1_post]; omega
    have hct : (vbytes ct).length = 65536 + 16 := by
      rw [ct_post, hA.seal_len, bvals_length]
      show s.length + 16 = _
      rw [s_post1, i2_post, i1_post]; omega
    have hsl : sealLen rest.val = 65552 + sealLen (rest.val - 65536) := by
      simp only [sealLen]
      rw [show rest.val = (rest.val - 65536) + 65536 * 1 by omega, Nat.add_mul_div_left _ _ (by norm_num)]
      omega
    step with extend_spec out (alloc.vec.Vec.deref ct)
      (by rw [deref_len]; have := hct; simp only [vbytes, List.length_map] at this; rw [this]
          rw [rest_post, hlen] at hsl; rw [hsl] at hb; omega) as ⟨out1, hout1⟩
    have hov : counter.val + 1 ≤ U64.max := by
      have := Usize.bounds_eq
      have : pt.val.length ≤ Usize.max := pt.property
      rcases Usize.bounds_eq with h | h <;> simp [U32.max, U64.max] at h <;> scalar_tac
    rw [if_neg (lt_irrefl _)]
    step as ⟨counter1, hc1⟩
    have hvb : (vbytes out1).length = out.val.length + 65552 := by
      rw [hout1, List.length_append, bvals_deref, hct]; simp [vbytes]
    step with enc_loop_spec A hA pt key aad out1 i2 counter1
      (by rw [i2_post, i1_post]; rw [rest_post, hlen] at hr'; omega)
      (by rw [hc1, i2_post, i1_post, ← hc]; ring)
      (by have : out1.val.length = out.val.length + 65552 := by simpa [vbytes] using hvb
          rw [this, i2_post, i1_post]; rw [rest_post, hlen] at hsl hr'
          rw [show pt.val.length - (off.val + 65536) = pt.val.length - off.val - 65536 by omega]
          rw [hsl] at hb; omega) as ⟨r, hr2⟩
    rw [hr2, hout1, bvals_deref, ct_post, hc1, List.append_assoc]
    conv_rhs => rw [Spec.sealChunks, if_neg (by rw [hdrop]; simp only [Spec.chunkLen]; omega)]
    simp only [lt_irrefl, decide_false]
    rw [hs_eq s i2 s_post (by rw [i2_post]; omega), i2_post, i1_post, Nat.add_sub_cancel_left,
      List.drop_drop, Nat.add_comm]
    rfl
termination_by pt.val.length - off.val
decreasing_by
  rw [i2_post, i1_post]; rw [rest_post, hlen] at hr'; omega

/-- Result of opening a payload, as the Rust loop reports it. -/
def DecRel (spec : Option (List Nat)) (out : List Nat)
    (r : core.result.Result (alloc.vec.Vec U8) Error) : Prop :=
  match spec, r with
  | none, .Err e => e = .Decryption
  | some p, .Ok v => vbytes v = out ++ p
  | _, _ => False

theorem dec_loop_spec (A : Spec.AeadPrims) (hA : AeadOK A) (key aad : Array U8 32#usize) (ct : Slice U8)
    (out : alloc.vec.Vec U8) (off : Usize) (counter : U64)
    (hoff : off.val ≤ ct.val.length) (hc : counter.val * 65552 = off.val)
    (hout : out.val.length ≤ off.val) :
    format.decrypt_chunks_loop key aad ct out off counter ⦃ r =>
      DecRel (Spec.openChunks A (abytes key) (abytes aad) counter.val ((bvals ct).drop off.val))
        (vbytes out) r ⦄ := by
  unfold format.decrypt_chunks_loop
  have hT := TAG_LEN_val
  have hlen : ct.len.val = ct.val.length := by simp [Slice.len]
  have hmax : ct.val.length ≤ Usize.max := ct.property
  step*
  · have hr := ‹rest < format.TAG_LEN›
    have : rest.val < 16 := by rw [← hT]; exact hr
    have hd : ((bvals ct).drop off.val).length = rest.val := by
      rw [List.length_drop, bvals_length, rest_post, hlen]
    rw [Spec.openChunks, if_pos (by rw [hd]; simp [Spec.tagLen]; omega)]
    rfl
  have hr0 := ‹¬rest < format.TAG_LEN›
  have hr16 : 16 ≤ rest.val := by rw [← hT]; scalar_tac
  have hdrop : ((bvals ct).drop off.val).length = rest.val := by
    rw [List.length_drop, bvals_length, rest_post, hlen]
  by_cases hr : rest < i2
  · have h2 : i2.val = 65552 := by rw [i2_post, i1_post, hT]
    have hr' : rest.val < 65552 := by rw [← h2]; exact hr
    simp only [hr, ite_true]
    step*
    all_goals
      have h3 : i3.val = 65552 := by rw [i3_post, i1_post, hT]
      have hr3 : rest < i3 := by scalar_tac
      have hsv : bvals s = (bvals ct).drop off.val := by
        rw [bvals_slice_s ct s _ _ s_post, i4_post, Nat.add_sub_cancel_left]
        exact List.take_of_length_le (by rw [hdrop])
      have hsp : Spec.openChunks A (abytes key) (abytes aad) counter.val ((bvals ct).drop off.val) =
          A.Open (abytes key) (Spec.nonce counter.val true) (abytes aad) ((bvals ct).drop off.val) := by
        rw [Spec.openChunks, if_neg (by rw [hdrop]; simp [Spec.tagLen]; omega),
          if_pos (by rw [hdrop]; simp [Spec.chunkLen, Spec.tagLen]; omega)]
      rw [decide_eq_true hr3, hsv, ← hsp] at o_post
    · have ho := ‹o = none›; rw [ho] at o_post; rw [← o_post]; rfl
    · have ho := ‹o = some pt›
      rw [ho] at o_post
      have hpl : (vbytes pt).length + 16 = rest.val := by
        have := hA.open_len _ _ _ _ _ (hsp ▸ o_post.symm); rw [this, hdrop]
      have hfits : out.val.length + pt.val.length ≤ ct.val.length := by
        simp only [vbytes, List.length_map, rest_post, hlen] at hpl
        omega
      step with extend_spec out (alloc.vec.Vec.deref pt)
        (by rw [deref_len]; exact hfits.trans hmax) as ⟨out1, hout1⟩
      step*
      rw [← o_post, Option.map_some]
      simp only [DecRel, hout1, bvals_deref]
  · simp only [hr, ite_false]
    step*
    case hc =>
      show s.length ≤ 65552
      rw [s_post1, i4_post, n_post, i1_post, hT]; omega
    all_goals
      have h2 : i2.val = 65552 := by rw [i2_post, i1_post, hT]
      have hr' : 65552 ≤ rest.val := by rw [← h2]; scalar_tac
      have hn : n.val = 65552 := by rw [n_post, i1_post, hT]
      have hn3 : ¬ n < i3 := by scalar_tac
      have hsv : bvals s = ((bvals ct).drop off.val).take 65552 := by
        rw [bvals_slice_s ct s _ _ s_post, i4_post, Nat.add_sub_cancel_left, hn]; rfl
      have hsp : Spec.openChunks A (abytes key) (abytes aad) counter.val ((bvals ct).drop off.val) =
          match A.Open (abytes key) (Spec.nonce counter.val false) (abytes aad)
              (((bvals ct).drop off.val).take 65552) with
          | none => none
          | some p => (Spec.openChunks A (abytes key) (abytes aad) (counter.val + 1)
              (((bvals ct).drop off.val).drop 65552)).map (p ++ ·) := by
        rw [Spec.openChunks, if_neg (by rw [hdrop]; simp [Spec.tagLen]; omega),
          if_neg (by rw [hdrop]; simp [Spec.chunkLen, Spec.tagLen]; omega)]
        rfl
      rw [decide_eq_false hn3, hsv] at o_post
      rw [hsp, ← o_post]
    · have ho := ‹o = none›; rw [ho]; rfl
    · have ho := ‹o = some pt›
      rw [ho] at o_post ⊢
      have hpl : (vbytes pt).length + 16 = 65552 := by
        have := hA.open_len _ _ _ _ _ o_post.symm; rw [this, List.length_take, hdrop]; omega
      have hovf : counter.val + 1 ≤ U64.max := by
        have : ct.val.length ≤ Usize.max := ct.property
        rcases Usize.bounds_eq with h | h <;> simp [U32.max, U64.max] at h <;> scalar_tac
      have hfits : out.val.length + pt.val.length ≤ ct.val.length := by
        simp only [vbytes, List.length_map] at hpl
        rw [rest_post, hlen] at hr'
        omega
      step with extend_spec out (alloc.vec.Vec.deref pt)
        (by rw [deref_len]; exact hfits.trans hmax) as ⟨out1, hout1⟩
      step*
      all_goals
        have hl1 : out1.val.length = out.val.length + 65536 := by
          have := congrArg List.length hout1
          simp only [vbytes, List.length_append, List.length_map, bvals_deref] at this hpl; omega
      all_goals try (rw [hl1, i4_post, hn]; omega)
      have hd : (bvals ct).drop i4.val = ((bvals ct).drop off.val).drop 65552 := by
        rw [List.drop_drop, i4_post, hn, Nat.add_comm]
      rw [counter1_post, hd, hout1, bvals_deref] at r_post
      simp only [Option.map_some]
      revert r_post
      cases Spec.openChunks A (abytes key) (abytes aad) (counter.val + 1)
          (((bvals ct).drop off.val).drop 65552) <;> cases r <;> simp [DecRel]
termination_by ct.val.length - off.val
decreasing_by
  rw [i4_post, hn]; rw [rest_post, hlen] at hr'; omega

theorem vec_new_val : (alloc.vec.Vec.new U8).val = [] := by
  unfold alloc.vec.Vec.new; exact alloc.vec.Vec.from_val _ _

@[step]
theorem decrypt_chunks_spec (A : Spec.AeadPrims) (hA : AeadOK A) (key aad : Array U8 32#usize) (ct : Slice U8) :
    format.decrypt_chunks key aad ct ⦃ r =>
      DecRel (Spec.openChunks A (abytes key) (abytes aad) 0 (bvals ct)) [] r ⦄ := by
  unfold format.decrypt_chunks alloc.vec.Vec.with_capacity
  step with dec_loop_spec A hA key aad ct (alloc.vec.Vec.new U8) 0#usize 0#u64 (by simp) (by simp)
    (by rw [vec_new_val]; simp) as ⟨r, hr⟩
  rw [vbytes, vec_new_val, List.map_nil] at hr
  simpa using hr

/-! ## Encrypting and decrypting a file -/

/-- The Rust error for each way decryption can fail. -/
def errOf : Spec.FileError → Error
  | .format => .Format
  | .invalidKey => .InvalidKey
  | .decryption => .Decryption

/-- A Rust result agrees with a specification result. -/
def FileRel (spec : Except Spec.FileError (List Nat)) (r : core.result.Result (alloc.vec.Vec U8) Error) : Prop :=
  match spec, r with
  | .error e, .Err e' => e' = errOf e
  | .ok v, .Ok x => vbytes x = v
  | _, _ => False

theorem sealLen_le (L : Nat) : sealLen L ≤ L + L / 4096 + 16 := by
  simp only [sealLen]; omega

/-- The allocation requested by the encoder fits under the existing file bound
    and accounts for the header and every payload byte. -/
@[step]
theorem encrypted_len_spec (n : Usize) (hn : 1140 + n.val + n.val / 4096 ≤ Usize.max) :
    format.encrypted_len n ⦃ size => size.val = 1124 + sealLen n.val ⦄ := by
  unfold format.encrypted_len
  have htag := TAG_LEN_val
  step*
  simp_all [sealLen]
  omega

/-- Encryption (src/format.rs `encrypt_bytes_derand`) is `Spec.encryptFile`, for
    any plaintext whose ciphertext fits in memory. -/
theorem encrypt_bytes_derand_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A) (pk : hybrid.PublicKey) (eseed : Array U8 64#usize)
    (pt : Slice U8) (hpt : 1140 + pt.val.length + pt.val.length / 4096 ≤ Usize.max) :
    format.encrypt_bytes_derand pk eseed pt ⦃ r =>
      FileRel (Spec.encryptFile P X A (abytes pk.ek ++ abytes pk.x) (abytes eseed) (bvals pt)) r ⦄ := by
  unfold format.encrypt_bytes_derand
  step with encapsulate_derand_spec P hP X hX pk eseed as ⟨r0, hr0⟩
  unfold Spec.encryptFile
  rcases hE : Spec.encapsulateDerand P X (abytes pk.ek ++ abytes pk.x) (abytes eseed) with _ | ⟨ss', enc'⟩ <;>
    rw [hE] at hr0 <;> rcases r0 with ⟨ss, enc⟩ | e <;> simp only [ResRel] at hr0
  · simp only [WP.spec_ok, FileRel, hr0]; rfl
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hr0
    simp only []
    step*
    step with hP.h s as ⟨aad, haad⟩
    have hlen : 1140 + pt.len.val + pt.len.val / 4096 ≤ Usize.max := by
      simpa [Slice.len] using hpt
    step*
    unfold alloc.vec.Vec.with_capacity
    step with extend_spec (alloc.vec.Vec.new U8) s1 (by
      rw [vec_new_val, s1_post, Array.val_to_slice, len_arr]; simp; omega) as ⟨out, hout⟩
    have hol : out.val.length = 1124 := by
      have := congrArg List.length hout
      simp only [vbytes, vec_new_val, List.map_nil, List.nil_append, List.length_map, bvals_length,
        s1_post] at this
      rw [this]; show header.to_slice.val.length = 1124; rw [Array.val_to_slice, len_arr]; rfl
    step with enc_loop_spec A hA pt key aad out 0#usize 0#u64 (by simp) (by simp)
      (by rw [hol]; have := sealLen_le pt.val.length
          simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero]; omega)
      as ⟨out1, hout1⟩
    step*
    simp only [FileRel]
    rw [hout1, hout, s1_post, bvals_to_slice, header_post, vbytes, vec_new_val, List.map_nil,
      List.nil_append, haad, s_post, bvals_to_slice, header_post, key_post, ← h1, ← h2]
    simp

/-- For every RNG outcome, even a partially filled seed on failure, the wrapper
    returns either the RNG error or the deterministic encoder's exact result. -/
theorem encrypt_bytes_spec (pk : hybrid.PublicKey) (pt : Slice U8) (success : Bool)
    (eseed : Array U8 64#usize)
    (ho : primitives.random_fill (Array.repeat 64#usize 0#u8) = ok (success, eseed)) :
    format.encrypt_bytes pk pt =
      if success then format.encrypt_bytes_derand pk eseed pt else ok (.Err Error.Rng) := by
  simp only [format.encrypt_bytes, ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp [lift, Array.to_slice_mut, primitives.wipe_bytes]

/-- Decryption (src/format.rs `decrypt_bytes`) is `Spec.decryptFile`, for the
    secret key expanded from `seed`. -/
theorem decrypt_bytes_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A) (sk : hybrid.SecretKey) (seed : List Nat)
    (hsk : SKOf P X sk seed) (data : Slice U8) :
    format.decrypt_bytes sk data ⦃ r => FileRel (Spec.decryptFile P X A seed (bvals data)) r ⦄ := by
  unfold format.decrypt_bytes
  have hlen : data.len.val = (bvals data).length := by simp [Slice.len, bvals]
  step*
  · -- shorter than the header
    have h := ‹data.len < i1›
    have : (bvals data).length < Spec.headerLen := by
      rw [← hlen, Spec.headerLen, ← i1_post]; exact h
    unfold Spec.decryptFile
    rw [if_pos (Or.inl this)]; rfl
  all_goals
    have hl : Spec.headerLen ≤ (bvals data).length := by
      have h := ‹¬data.len < i1›; rw [← hlen, Spec.headerLen, ← i1_post]; scalar_tac
    have l1 : s1.val.length = 1124 := by
      rw [s1_post, i1_post]; simp [List.slice]; simp [Spec.headerLen, bvals] at hl; omega
    have hhead : abytes (to_slice_mut_back s2) = (bvals data).take 1124 := by
      rw [to_slice_mut_back_post, copy_fresh s s2 s1 s_post s2_post l1,
        bvals_slice_s data s1 _ _ s1_post, i1_post]; rfl
    have hmagic : s3.val = s4.val ↔ (bvals data).take 4 = Spec.magic := by
      rw [← bvals_inj, bvals_slice' _ s3 _ _ s3_post, hhead, s4_post, bvals_to_slice, abytes_magic]
      simp [Spec.chunk, List.take_take]
  case h2 =>
    have hb := ‹¬b = true›
    unfold Spec.decryptFile
    rw [if_pos (Or.inr (fun h => hb (b_post.mpr (hmagic.mpr h))))]; rfl
  all_goals
    have hm : (bvals data).take 4 = Spec.magic := hmagic.mp (b_post.mp ‹b = true›)
    have l6 : s6.val.length = 1120 := by
      rw [s6_post, i1_post]; simp [List.slice, Array.val_to_slice, len_arr]
    have henc : abytes (to_slice_mut_back1 s7) = Spec.chunk (bvals data) 4 1120 := by
      rw [to_slice_mut_back1_post, copy_fresh s5 s7 s6 s5_post s7_post l6,
        bvals_slice' _ s6 _ _ s6_post, hhead, i1_post]
      simp [Spec.chunk, List.drop_take]
    rw [henc] at r_post
    have hdec : Spec.decryptFile P X A seed (bvals data) =
        match Spec.decapsulate P X seed (Spec.chunk (bvals data) 4 1120) with
        | none => .error .invalidKey
        | some ss =>
          match Spec.openChunks A (Spec.payloadKey P ss) (P.H ((bvals data).take Spec.headerLen)) 0
              ((bvals data).drop Spec.headerLen) with
          | none => .error .decryption
          | some pt => .ok pt := by
      unfold Spec.decryptFile
      rw [if_neg (by simp only [not_or, not_lt, ne_eq, not_not]; exact ⟨hl, hm⟩)]
      rfl
    rw [hdec]
  · have hr := ‹r = core.result.Result.Ok ss›
    rw [hr] at r_post
    step with hP.h s8 as ⟨aad, haad⟩
    step*
    have hs9 : bvals s9 = (bvals data).drop Spec.headerLen := by
      rw [bvals_slice_s data s9 _ _ s9_post, i1_post, hlen]
      simp [Spec.chunk, Spec.headerLen]
    rw [haad, s8_post, bvals_to_slice, hhead, key_post, hs9] at res_post
    rcases hD : Spec.decapsulate P X seed (Spec.chunk (bvals data) 4 1120) with _ | ss'
    · rw [hD] at r_post; simp [ResRel] at r_post
    · rw [hD] at r_post; simp only [ResRel] at r_post
      rw [← r_post]
      simp only [Spec.headerLen] at res_post ⊢
      revert res_post
      cases Spec.openChunks A (Spec.payloadKey P (abytes ss)) (P.H ((bvals data).take 1124)) 0
          ((bvals data).drop 1124) <;> cases res <;> simp [DecRel, FileRel, errOf]
  · -- X-Wing rejects
    have he := ‹r = core.result.Result.Err e›
    rw [he] at r_post
    revert r_post
    cases Spec.decapsulate P X seed (Spec.chunk (bvals data) 4 1120) <;> simp [ResRel, FileRel, errOf]

theorem publicKey_of (P : Spec.Prims) (X : Spec.XPrims) (sk : hybrid.SecretKey) (seed : List Nat)
    (hsk : SKOf P X sk seed) :
    Spec.publicKey P X seed = abytes sk.public.ek ++ abytes sk.public.x := by
  unfold Spec.publicKey; rw [hsk.2]

/-- Round trip in Rust: decrypting what `encrypt_bytes_derand` produced for a
    key pair returns the plaintext, provided ChaCha20-Poly1305 and X-Wing are
    correct (Open inverts Seal; Decapsulate recovers the encapsulated secret). -/
theorem decrypt_encrypt_bytes (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A)
    (hopen : ∀ k n a m, A.Open k n a (A.Seal k n a m) = some m)
    (sk : hybrid.SecretKey) (seed : List Nat) (hsk : SKOf P X sk seed)
    (eseed : Array U8 64#usize) (pt : Slice U8)
    (hpt : 1140 + pt.val.length + pt.val.length / 4096 ≤ Usize.max)
    (hkem : ∀ ss enc, Spec.encapsulateDerand P X (Spec.publicKey P X seed) (abytes eseed) = some (ss, enc) →
      Spec.decapsulate P X seed enc = some ss ∧ enc.length = 1120) :
    format.encrypt_bytes_derand sk.public eseed pt ⦃ r => ∀ c, r = .Ok c →
      format.decrypt_bytes sk (alloc.vec.Vec.deref c) ⦃ r' => ∃ v, r' = .Ok v ∧ vbytes v = bvals pt ⦄ ⦄ := by
  apply WP.spec_mono (encrypt_bytes_derand_spec P hP X hX A hA sk.public eseed pt hpt)
  intro r hr c hc
  rw [hc] at hr
  rw [← publicKey_of P X sk seed hsk] at hr
  have henc : Spec.encryptFile P X A (Spec.publicKey P X seed) (abytes eseed) (bvals pt) = .ok (vbytes c) := by
    revert hr
    cases Spec.encryptFile P X A (Spec.publicKey P X seed) (abytes eseed) (bvals pt) <;> simp [FileRel]
    exact fun h => h.symm
  have hrt := Spec.decryptFile_encryptFile P X A ⟨hopen, hA.seal_len⟩ seed (abytes eseed) (bvals pt)
    (vbytes c) hkem henc
  apply WP.spec_mono (decrypt_bytes_spec P hP X hX A hA sk seed hsk (alloc.vec.Vec.deref c))
  intro r' hr'
  rw [bvals_deref, hrt] at hr'
  cases r' with
  | Ok v => exact ⟨v, rfl, hr'⟩
  | Err e => simp [FileRel] at hr'

end qum
