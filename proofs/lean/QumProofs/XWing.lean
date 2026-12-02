import QumProofs.Kpke
import QumProofs.XWingSpec
open Aeneas Aeneas.Std Result

/-!
# The public API (src/mlkem.rs) and X-Wing (src/hybrid.rs)

`XPrimsOK X` states that the Rust X25519 and SHAKE256-96 primitives compute
`X`; with `PrimsOK P` for the ML-KEM primitives, every theorem holds for any
such `P`, `X`. The OS random number generator is opaque: the theorems about
`keygen`, `encaps`, `generate` and `encapsulate` cover failure and any bytes
written to the caller on success.
-/

namespace qum

/-- The X-Wing contract. For Spec.Exec.xPrims, exec_xPrimsOK proves every field. -/
structure XPrimsOK (X : Spec.XPrims) : Prop where
  shake : ∀ s, keccak.shake256_96 s ⦃ e => abytes e = X.SHAKE96 (abytes s) ⦄
  base : ∀ k, x25519.x25519_base k ⦃ r => abytes r = X.X25519 (abytes k) Spec.x25519Base ⦄
  dh : ∀ k u, x25519.x25519 k u ⦃ r => abytes r = X.X25519 (abytes k) (abytes u) ⦄

/-! ## Constants -/

@[step] theorem mlkem_EK_LEN_spec : mlkem.EK_LEN ⦃ x => x.val = 1184 ⦄ := by
  unfold mlkem.EK_LEN; exact EK_LEN_spec
@[step] theorem mlkem_CT_LEN_spec : mlkem.CT_LEN ⦃ x => x.val = 1088 ⦄ := by
  unfold mlkem.CT_LEN; exact CT_LEN_spec
@[step] theorem PUBLIC_KEY_LEN_spec : hybrid.PUBLIC_KEY_LEN ⦃ x => x.val = 1216 ⦄ := by
  unfold hybrid.PUBLIC_KEY_LEN; step*
@[step] theorem CIPHERTEXT_LEN_spec : hybrid.CIPHERTEXT_LEN ⦃ x => x.val = 1120 ⦄ := by
  unfold hybrid.CIPHERTEXT_LEN; step*
theorem SECRET_KEY_LEN_val : hybrid.SECRET_KEY_LEN.val = 32 := by simp [hybrid.SECRET_KEY_LEN]

/-! ## Byte buffers -/

/-- Copying `src` into a view of `a` right after the part already written. -/
theorem copy_append {n : Usize} (a : Array U8 n) (s s' src : Slice U8) (A R : List Nat)
    (hs : s.val = a.val) (ha : abytes a = A ++ R)
    (h' : s'.val = s.val.setSlice! A.length src.val) (hl : src.val.length ≤ R.length) :
    abytes (a.from_slice s') = A ++ bvals src ++ R.drop src.val.length := by
  have e := copy_into a s s' src _ hs h'
  rw [abytes_from_slice _ _ e.2, e.1, ha, setSlice_append _ _ _ (by rw [bvals_length]; exact hl),
    bvals_length]

theorem abytes_repeat' {n : Usize} : abytes (Array.repeat n 0#u8) = [] ++ List.replicate n.val 0 := by
  rw [abytes_repeat, List.nil_append]

theorem bvals_slice' {n : Usize} (a : Array U8 n) (s : Slice U8) (lo hi : Nat)
    (h : s.val = List.slice lo hi a.to_slice.val) : bvals s = Spec.chunk (abytes a) lo (hi - lo) :=
  bvals_slice a s lo hi (by rw [h, Array.val_to_slice])

theorem abytes_label : abytes hybrid.XWING_LABEL = Spec.xwingLabel := by
  simp [abytes, hybrid.XWING_LABEL, Spec.xwingLabel]

/-- Combiner (draft §5.3). -/
@[step]
theorem combiner_spec (P : Spec.Prims) (hP : PrimsOK P) (ss_m ss_x ct_x pk_x : Array U8 32#usize) :
    hybrid.combiner ss_m ss_x ct_x pk_x ⦃ out =>
      abytes out = Spec.combiner P (abytes ss_m) (abytes ss_x) (abytes ct_x) (abytes pk_x) ⦄ := by
  unfold hybrid.combiner
  step*
  step with hP.h s15 as ⟨out, hout⟩
  step*
  have b32 : ∀ (a : Array U8 32#usize), (bvals a.to_slice).length = 32 := by
    intro a; rw [bvals_to_slice, abytes_length]; rfl
  have v32 : ∀ (a : Array U8 32#usize), a.to_slice.val.length = 32 := by
    intro a; rw [Array.val_to_slice, len_arr]; rfl
  have e1 := copy_append _ s s2 s1 [] (List.replicate 134 0) s_post abytes_repeat'
    (by rw [s2_post]; rfl) (by rw [s1_post, v32]; simp)
  rw [← to_slice_mut_back_post] at e1
  have e2 := copy_append _ s3 s5 s4 _ _ s3_post e1
    (by rw [s5_post, s1_post]; simp [b32]) (by rw [s4_post, v32]; simp [s1_post, v32])
  rw [← to_slice_mut_back1_post] at e2
  have e3 := copy_append _ s6 s8 s7 _ _ s6_post e2
    (by rw [s8_post, s1_post, s4_post]; simp [b32]) (by rw [s7_post, v32]; simp [s1_post, s4_post, v32])
  rw [← to_slice_mut_back2_post] at e3
  have e4 := copy_append _ s9 s11 s10 _ _ s9_post e3
    (by rw [s11_post, s1_post, s4_post, s7_post]; simp [b32]) (by rw [s10_post, v32]; simp [s1_post, s4_post, s7_post, v32])
  rw [← to_slice_mut_back3_post] at e4
  have e5 := copy_append _ s12 s14 s13 _ _ s12_post e4
    (by rw [s14_post, s1_post, s4_post, s7_post, s10_post]; simp [b32])
    (by rw [s13_post, Array.val_to_slice, len_arr]; simp [s1_post, s4_post, s7_post, s10_post, v32])
  rw [← to_slice_mut_back4_post] at e5
  rw [hout, s15_post, bvals_to_slice, e5, s1_post, s4_post, s7_post, s10_post, s13_post,
    bvals_to_slice, bvals_to_slice, bvals_to_slice, bvals_to_slice, bvals_to_slice, abytes_label,
    List.drop_eq_nil_of_le (by simp)]
  simp [Spec.combiner]

/-! ## Keys -/

/-- `sk` is the expanded form of the seed `seed` (draft §5.2). Every
    `SecretKey` is built by `from_seed` (its fields are private), so this
    holds for all of them; see `from_seed_spec`. -/
def SKOf (P : Spec.Prims) (X : Spec.XPrims) (sk : hybrid.SecretKey) (seed : List Nat) : Prop :=
  abytes sk.seed = seed ∧
    Spec.expandKey P X seed = (abytes sk.dk, abytes sk.x, abytes sk.public.ek, abytes sk.public.x)

/-- Pattern of a chunk of `src` copied into a fresh array. -/
theorem copy_chunk {n m : Usize} (src : Array U8 m) (s s1 s2 : Slice U8) (lo hi : Nat)
    (hs : s.val = (Array.repeat n 0#u8).val)
    (h1 : s1.val = List.slice lo hi src.to_slice.val) (h2 : s2.val = s.val.setSlice! 0 s1.val)
    (hl : s1.val.length = n.val) (hn : hi - lo = n.val) :
    abytes ((Array.repeat n 0#u8).from_slice s2) = Spec.chunk (abytes src) lo n.val := by
  rw [copy_fresh s s2 s1 hs h2 hl, bvals_slice' src s1 lo hi h1, hn]

/-- expandDecapsulationKey (draft §5.2). -/
@[step]
theorem from_seed_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (seed : Array U8 32#usize) :
    hybrid.SecretKey.from_seed seed ⦃ sk => SKOf P X sk (abytes seed) ⦄ := by
  unfold hybrid.SecretKey.from_seed
  step with hX.shake seed as ⟨e, he⟩
  step*
  step with hX.base (to_slice_mut_back2 s8) as ⟨xp, hxp⟩
  step*
  have hd := copy_chunk e s s1 s2 0 32 s_post s1_post s2_post s1_post1 rfl
  have hz := copy_chunk e s3 s4 s5 32 64 s3_post s4_post s5_post s4_post1 rfl
  have hx := copy_chunk e s6 s7 s8 64 96 s6_post s7_post s8_post s7_post1 rfl
  rw [← to_slice_mut_back_post] at hd
  rw [← to_slice_mut_back1_post] at hz
  rw [← to_slice_mut_back2_post] at hx
  change _ = Spec.chunk (abytes e) 0 32 at hd
  change _ = Spec.chunk (abytes e) 32 32 at hz
  change _ = Spec.chunk (abytes e) 64 32 at hx
  refine ⟨rfl, ?_⟩
  unfold Spec.expandKey
  rw [← he]
  simp only []
  simp only [Spec.keyGenInternal] at ek_post
  rw [← hd, ← hz, ← ek_post, ← hx, ← hxp]

/-! ## The ML-KEM API (src/mlkem.rs, FIPS 203 §7) -/

/-- A Rust `Result` agrees with a specification's `Option`: `none` ↔ the error
    `InvalidKey`, `some v` ↔ `Ok x` with `f x = v`. -/
def ResRel {α β : Type} (f : α → β) (spec : Option β) (r : core.result.Result α Error) : Prop :=
  match spec, r with
  | none, .Err e => e = .InvalidKey
  | some v, .Ok x => f x = v
  | _, _ => False

/-- ML-KEM.KeyGen_internal (Algorithm 16). -/
theorem mlkem_keygen_internal_spec (P : Spec.Prims) (hP : PrimsOK P) (d z : Array U8 32#usize) :
    mlkem.keygen_internal d z ⦃ ek dk =>
      (abytes ek, abytes dk) = Spec.keyGenInternal P (abytes d) (abytes z) ⦄ := by
  unfold mlkem.keygen_internal
  exact keygen_internal_spec P hP d z

/-- ML-KEM.Encaps_internal (Algorithm 17) with the check of §7.2. -/
@[step]
theorem mlkem_encaps_internal_spec (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 1184#usize)
    (m : Array U8 32#usize) :
    mlkem.encaps_internal ek m ⦃ r =>
      ResRel (fun kc => (abytes kc.1, abytes kc.2)) (Spec.encapsInternal P (abytes ek) (abytes m)) r ⦄ := by
  unfold mlkem.encaps_internal
  step with encaps_internal_spec P hP ek m as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; rw [← ho]; rfl
  | some kc => simp only [WP.spec_ok]; rw [← ho]; rfl

/-- ML-KEM.Decaps (Algorithm 21) with the check of §7.3. -/
@[step]
theorem mlkem_decaps_spec (P : Spec.Prims) (hP : PrimsOK P) (dk : Array U8 2400#usize)
    (ct : Array U8 1088#usize) :
    mlkem.decaps dk ct ⦃ r => ResRel abytes (Spec.decapsInternal P (abytes dk) (abytes ct)) r ⦄ := by
  unfold mlkem.decaps
  step with decaps_internal_spec P hP dk ct as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]; rw [← ho]; rfl
  | some k => simp only [WP.spec_ok]; rw [← ho]; rfl

/-- ML-KEM.KeyGen (Algorithm 19): for whatever 64 bytes d ‖ z the RNG supplies,
    the keys are KeyGen_internal(d, z); an RNG failure gives the error `Rng`. -/
theorem mlkem_keygen_spec (P : Spec.Prims) (hP : PrimsOK P) (success : Bool) (seed : Array U8 64#usize)
    (ho : primitives.random_fill (Array.repeat 64#usize 0#u8) = ok (success, seed)) :
    mlkem.keygen ⦃ r => match success with
      | false => r = core.result.Result.Err Error.Rng
      | true => ∃ ek dk, r = core.result.Result.Ok (ek, dk) ∧
          (abytes ek, abytes dk) =
            Spec.keyGenInternal P (Spec.chunk (abytes seed) 0 32) (Spec.chunk (abytes seed) 32 32) ⦄ := by
  unfold mlkem.keygen
  simp only [ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · step*
  · step*
    have hd := copy_chunk seed s s1 s2 0 32 s_post s1_post s2_post s1_post1 rfl
    have hz := copy_chunk seed s3 s4 s5 32 64 s3_post s4_post s5_post s4_post1 rfl
    rw [← to_slice_mut_back_post] at hd
    rw [← to_slice_mut_back1_post] at hz
    change _ = Spec.chunk (abytes seed) 0 32 at hd
    change _ = Spec.chunk (abytes seed) 32 32 at hz
    refine ⟨out.1, out.2, rfl, ?_⟩
    rw [← hd, ← hz]
    exact out_post

/-- ML-KEM.Encaps (Algorithm 20): for whatever m the RNG supplies, the result is
    Encaps_internal(ek, m); an RNG failure gives the error `Rng`. -/
theorem mlkem_encaps_spec (P : Spec.Prims) (hP : PrimsOK P) (ek : Array U8 1184#usize)
    (success : Bool) (m : Array U8 32#usize)
    (ho : primitives.random_fill (Array.repeat 32#usize 0#u8) = ok (success, m)) :
    mlkem.encaps ek ⦃ r => match success with
      | false => r = core.result.Result.Err Error.Rng
      | true => ResRel (fun (kc : Array U8 32#usize × Array U8 1088#usize) => (abytes kc.1, abytes kc.2))
          (Spec.encapsInternal P (abytes ek) (abytes m)) r ⦄ := by
  unfold mlkem.encaps
  simp only [ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

/-! ## X-Wing keys (src/hybrid.rs, draft §5.2) -/

/-- pk = pk_M ‖ pk_X. -/
@[step]
theorem encode_spec (pk : hybrid.PublicKey) :
    hybrid.PublicKey.encode pk ⦃ out => abytes out = abytes pk.ek ++ abytes pk.x ⦄ := by
  unfold hybrid.PublicKey.encode
  step*
  have l1 : s1.val.length = 1184 := by rw [s1_post, Array.val_to_slice, len_arr]; rfl
  have l4 : s4.val.length = 32 := by rw [s4_post, Array.val_to_slice, len_arr]; rfl
  have e1 := copy_append _ s s2 s1 [] (List.replicate 1216 0) s_post abytes_repeat'
    (by rw [s2_post]; rfl) (by rw [l1, List.length_replicate]; omega)
  rw [← to_slice_mut_back_post] at e1
  have e2 := copy_append _ s3 s5 s4 _ _ s3_post e1
    (by rw [s5_post, i_post]; congr 1; rw [List.nil_append, bvals_length]; exact l1.symm)
    (by rw [l4, List.length_drop, List.length_replicate, l1])
  rw [← to_slice_mut_back1_post] at e2
  rw [e2, l1, l4, List.drop_drop, List.drop_eq_nil_of_le (by rw [List.length_replicate]),
    List.append_nil, List.nil_append, s1_post, s4_post, bvals_to_slice, bvals_to_slice]

/-- The public key of a secret key is GenerateKeyPairDerand's pk (§5.2). -/
theorem public_key_spec (P : Spec.Prims) (X : Spec.XPrims) (sk : hybrid.SecretKey) (seed : List Nat)
    (hsk : SKOf P X sk seed) :
    hybrid.PublicKey.encode sk.public ⦃ out => abytes out = Spec.publicKey P X seed ⦄ := by
  step*
  unfold Spec.publicKey
  rw [hsk.2, out_post]

/-- `PublicKey::to_bytes` returns `encode` as a `Vec`. -/
theorem pk_to_bytes_spec (pk : hybrid.PublicKey) :
    hybrid.PublicKey.to_bytes pk ⦃ v => v.val.map (·.val) = abytes pk.ek ++ abytes pk.x ⦄ := by
  unfold hybrid.PublicKey.to_bytes
  step*
  rename_i hsa
  change List.map _ v.slice.val = _
  rw [← s_post, hsa, Array.val_to_slice]
  exact a_post

theorem chunk_left (A B : List Nat) : Spec.chunk (A ++ B) 0 A.length = A := by
  simp [Spec.chunk]

theorem chunk_right (A B : List Nat) (n : Nat) (h : B.length = n) :
    Spec.chunk (A ++ B) A.length n = B := by
  simp [Spec.chunk, ← h]

theorem chunk_left' (A B : List Nat) (n : Nat) (h : A.length = n) : Spec.chunk (A ++ B) 0 n = A := by
  rw [← h]; exact chunk_left A B

theorem chunk_right' (A B : List Nat) (m n : Nat) (hA : A.length = m) (hB : B.length = n) :
    Spec.chunk (A ++ B) m n = B := by
  rw [← hA]; exact chunk_right A B n hB

theorem bvals_slice_s (b s : Slice U8) (lo hi : Nat) (h : s.val = List.slice lo hi b.val) :
    bvals s = Spec.chunk (bvals b) lo (hi - lo) := by
  simp [bvals, h, List.slice, Spec.chunk, List.map_take, List.map_drop]

/-- A slice of length 1216 is the encoding of the public key `from_bytes` returns;
    any other length is rejected. -/
theorem pk_from_bytes_spec (b : Slice U8) :
    hybrid.PublicKey.from_bytes b ⦃ r =>
      (b.length = 1216 → ∃ pk, r = core.result.Result.Ok pk ∧ abytes pk.ek ++ abytes pk.x = bvals b) ∧
      (b.length ≠ 1216 → r = core.result.Result.Err Error.InvalidKey) ⦄ := by
  unfold hybrid.PublicKey.from_bytes
  step*
  · have heq := ‹¬(b.len != i1) = true›
    have hl : b.val.length = 1216 := by
      simp only [bne_iff_ne, ne_eq, not_not] at heq
      have := congrArg UScalar.val heq; rw [i1_post] at this; simpa [Slice.len] using this
    have l1 : s1.val.length = 1184 := by rw [s1_post, i2_post]; simp [List.slice, hl]
    have l4 : s4.val.length = 32 := by rw [s4_post, i2_post, i1_post]; simp [List.slice, hl]
    have he := copy_fresh s s2 s1 s_post s2_post l1
    have hx := copy_fresh s3 s5 s4 s3_post s5_post l4
    rw [← to_slice_mut_back_post] at he
    rw [← to_slice_mut_back1_post] at hx
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun h => absurd (by simpa [Slice.length] using hl) h⟩
    rw [he, hx, bvals_slice_s b s1 _ _ s1_post, bvals_slice_s b s4 _ _ s4_post, i1_post, i2_post]
    have hb : (bvals b).length = 1216 := by rw [bvals_length]; exact hl
    simp only [Spec.chunk, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (l := List.drop 1184 (bvals b)) (by simp [hb]), List.take_append_drop]

/-- `SecretKey::generate`: the key expanded from whatever seed the RNG supplies. -/
theorem generate_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (success : Bool) (seed : Array U8 32#usize)
    (ho : primitives.random_fill (Array.repeat 32#usize 0#u8) = ok (success, seed)) :
    hybrid.SecretKey.generate ⦃ r => match success with
      | false => r = core.result.Result.Err Error.Rng
      | true => ∃ sk, r = core.result.Result.Ok sk ∧ SKOf P X sk (abytes seed) ⦄ := by
  unfold hybrid.SecretKey.generate
  simp only [ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

/-- `SecretKey::from_bytes`: a 32-byte seed is expanded; any other length is rejected. -/
theorem sk_from_bytes_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (b : Slice U8) :
    hybrid.SecretKey.from_bytes b ⦃ r =>
      (b.length = 32 → ∃ sk, r = core.result.Result.Ok sk ∧ SKOf P X sk (bvals b)) ∧
      (b.length ≠ 32 → r = core.result.Result.Err Error.InvalidKey) ⦄ := by
  unfold hybrid.SecretKey.from_bytes
  have hK := SECRET_KEY_LEN_val
  step*
  have heq := ‹¬(b.len != hybrid.SECRET_KEY_LEN) = true›
  simp only [bne_iff_ne, ne_eq, not_not] at heq
  have hl : b.val.length = 32 := by
    have := congrArg UScalar.val heq; rw [hK] at this; simpa [Slice.len] using this
  have hseed := copy_fresh s s1 b s_post s1_post hl
  rw [← to_slice_mut_back_post] at hseed
  rw [hseed] at sk_post
  exact ⟨fun _ => ⟨sk, rfl, sk_post⟩, fun h => absurd (by simpa [Slice.length] using hl) h⟩

/-- `SecretKey::to_bytes` returns the seed. -/
theorem sk_to_bytes_spec (sk : hybrid.SecretKey) :
    hybrid.SecretKey.to_bytes sk ⦃ z => (z : Array U8 32#usize) = sk.seed ⦄ := by
  unfold hybrid.SecretKey.to_bytes
  simp only [zeroize.Zeroizing.new]
  exact (WP.spec_ok _).mpr (Eq.refl _)

/-! ## X-Wing encapsulation and decapsulation (draft §5.4, §5.5) -/

/-- EncapsulateDerand (draft §5.4.1), with pk = pk_M ‖ pk_X. -/
@[step]
theorem encapsulate_derand_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (pk : hybrid.PublicKey) (eseed : Array U8 64#usize) :
    hybrid.encapsulate_derand pk eseed ⦃ r =>
      ResRel (fun (sc : Array U8 32#usize × Array U8 1120#usize) => (abytes sc.1, abytes sc.2))
        (Spec.encapsulateDerand P X (abytes pk.ek ++ abytes pk.x) (abytes eseed)) r ⦄ := by
  unfold hybrid.encapsulate_derand
  step*
  step with hX.base (to_slice_mut_back1 s5) as ⟨ct_x, hct_x⟩
  step with hX.dh (to_slice_mut_back1 s5) pk.x as ⟨ss_x, hss_x⟩
  step with encaps_internal_spec P hP pk.ek (to_slice_mut_back s2) as ⟨o, ho⟩
  have hm := copy_chunk eseed s s1 s2 0 32 s_post s1_post s2_post s1_post1 rfl
  have hk := copy_chunk eseed s3 s4 s5 32 64 s3_post s4_post s5_post s4_post1 rfl
  rw [← to_slice_mut_back_post] at hm
  rw [← to_slice_mut_back1_post] at hk
  change _ = Spec.chunk (abytes eseed) 0 32 at hm
  change _ = Spec.chunk (abytes eseed) 32 32 at hk
  have hspec : Spec.encapsulateDerand P X (abytes pk.ek ++ abytes pk.x) (abytes eseed) =
      match o.map (fun kc => (abytes kc.1, abytes kc.2)) with
      | none => none
      | some (ssM, ctM) => some (Spec.combiner P ssM (abytes ss_x) (abytes ct_x) (abytes pk.x),
          ctM ++ abytes ct_x) := by
    have l1 : (abytes pk.ek).length = 1184 := abytes_length _
    have l2 : (abytes pk.x).length = 32 := abytes_length _
    unfold Spec.encapsulateDerand
    simp only [chunk_left' _ _ _ l1, chunk_right' _ _ _ _ l1 l2]
    rw [← hm, ← hk, ← hct_x, ← hss_x, ← ho]
    rfl
  rw [hspec]
  cases o with
  | none =>
    simp only [bind_tc_ok]
    step*
    rfl
  | some kc =>
    obtain ⟨ss_m, ct_m⟩ := kc
    simp only []
    step with combiner_spec P hP ss_m ss_x ct_x pk.x as ⟨ss, hss⟩
    step
    step as ⟨p6, hs6, hback2⟩
    obtain ⟨s6, back2⟩ := p6
    simp only at hs6 hback2 ⊢
    step as ⟨s7, hs7⟩
    step as ⟨s8, hs8⟩
    step as ⟨p9, hs9, hback3⟩
    obtain ⟨s9, back3⟩ := p9
    simp only at hs9 hback3 ⊢
    step as ⟨s10, hs10⟩
    step as ⟨i, hi⟩
    step as ⟨s11, hs11⟩
    step*
    have l7 : s7.val.length = 1088 := by rw [hs7, Array.val_to_slice, len_arr]; rfl
    have l10 : s10.val.length = 32 := by rw [hs10, Array.val_to_slice, len_arr]; rfl
    have e1 := copy_append _ s6 s8 s7 [] (List.replicate 1120 0) hs6 abytes_repeat'
      (by rw [hs8]; rfl) (by rw [l7, List.length_replicate]; omega)
    rw [← hback2] at e1
    have e2 := copy_append _ s9 s11 s10 _ _ hs9 e1
      (by rw [hs11, hi]; congr 1; rw [List.nil_append, bvals_length]; exact l7.symm)
      (by rw [l10, List.length_drop, List.length_replicate, l7])
    rw [← hback3] at e2
    rw [l7, l10, List.drop_drop, List.drop_eq_nil_of_le (by rw [List.length_replicate]),
      List.append_nil, List.nil_append, hs7, hs10, bvals_to_slice, bvals_to_slice] at e2
    simp only [Option.map_some, ResRel, e2, hss]

/-- Encapsulate: EncapsulateDerand with whatever 64-byte eseed the RNG supplies. -/
theorem encapsulate_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (pk : hybrid.PublicKey) (success : Bool) (eseed : Array U8 64#usize)
    (ho : primitives.random_fill (Array.repeat 64#usize 0#u8) = ok (success, eseed)) :
    hybrid.encapsulate pk ⦃ r => match success with
      | false => r = core.result.Result.Err Error.Rng
      | true => ResRel (fun (sc : Array U8 32#usize × Array U8 1120#usize) => (abytes sc.1, abytes sc.2))
          (Spec.encapsulateDerand P X (abytes pk.ek ++ abytes pk.x) (abytes eseed)) r ⦄ := by
  unfold hybrid.encapsulate
  simp only [ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

/-- Decapsulate (draft §5.5), for the secret key expanded from `seed`. -/
@[step]
theorem decapsulate_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (sk : hybrid.SecretKey) (seed : List Nat) (hsk : SKOf P X sk seed) (ct : Array U8 1120#usize) :
    hybrid.decapsulate sk ct ⦃ r => ResRel abytes (Spec.decapsulate P X seed (abytes ct)) r ⦄ := by
  unfold hybrid.decapsulate
  step*
  all_goals
    have hctm := copy_chunk ct s s1 s2 0 1088 s_post (by rw [s1_post, i_post]) s2_post
      (by rw [show s1.val.length = s1.length from rfl, s1_post1, i_post]; rfl) rfl
    have hctx := copy_chunk ct s3 s4 s5 1088 1120 s3_post (by rw [s4_post, i_post, i1_post]) s5_post
      (by rw [show s4.val.length = s4.length from rfl, s4_post1, i_post, i1_post]; rfl) rfl
    rw [← to_slice_mut_back_post] at hctm
    rw [← to_slice_mut_back1_post] at hctx
    change _ = Spec.chunk (abytes ct) 0 1088 at hctm
    change _ = Spec.chunk (abytes ct) 1088 32 at hctx
    have hdec : Spec.decapsulate P X seed (abytes ct) =
        match o.map abytes with
        | none => none
        | some ssM => some (Spec.combiner P ssM
            (X.X25519 (abytes sk.x) (abytes (to_slice_mut_back1 s5))) (abytes (to_slice_mut_back1 s5))
            (abytes sk.public.x)) := by
      unfold Spec.decapsulate
      rw [hsk.2, o_post, hctm, hctx]
      rfl
    rw [hdec]
  · rename_i hn; rw [hn]; rfl
  · rename_i hs
    step with hX.dh sk.x (to_slice_mut_back1 s5) as ⟨ss_x, hss_x⟩
    step with combiner_spec P hP ss_m ss_x (to_slice_mut_back1 s5) sk.public.x as ⟨ss, hss⟩
    step*
    rw [hs]
    simp only [Option.map_some, ResRel, hss, hss_x]

/-- Dropping a secret key wipes the seed, the ML-KEM decapsulation key and the
    X25519 secret (under the `zeroize` model of `FunsExternal.lean`). -/
theorem sk_drop_spec (sk : hybrid.SecretKey) :
    hybrid.SecretKey.Insts.CoreOpsDropDrop.drop sk ⦃ sk' =>
      abytes sk'.seed = List.replicate 32 0 ∧ abytes sk'.dk = List.replicate 2400 0 ∧
      abytes sk'.x = List.replicate 32 0 ⦄ := by
  unfold hybrid.SecretKey.Insts.CoreOpsDropDrop.drop primitives.wipe32 primitives.wipe_bytes
  step*
  refine ⟨abytes_repeat, ?_, abytes_repeat⟩
  have hl : s.val.length = 2400 := by rw [s_post, len_arr]; rfl
  rw [to_slice_mut_back_post, abytes_from_slice _ _ (by rw [Slice.from_val, List.length_replicate, hl]; rfl),
    bvals, Slice.from_val, List.map_replicate, hl]
  rfl

end qum
