import QumProofs.StreamChunks

open Aeneas Aeneas.Std Result
namespace qum.stream_core

def encryptionTranscript : Except Spec.FileError (List Nat) → Transcript
  | .ok bytes => .success bytes
  | .error e => .reject e

/-- Before the first authenticated payload block the output is empty. With a
    usable header, the output is the concatenation of successive successful
    opens in chunkTranscript, up to the first rejection (or the final block). -/
noncomputable def decryptionTranscript (P : Spec.Prims) (X : Spec.XPrims) (A : Spec.AeadPrims)
    (seed data : List Nat) : Transcript := by
  classical
  exact if data.length < Spec.headerLen ∨ data.take 4 ≠ Spec.magic then .reject .format else
    match Spec.decapsulate P X seed (Spec.chunk data 4 1120) with
    | none => .reject .invalidKey
    | some ss => chunkTranscript .Open A (Spec.payloadKey P ss) (P.H (data.take Spec.headerLen))
        0 (data.drop Spec.headerLen)

theorem decryptionTranscript_result (P : Spec.Prims) (X : Spec.XPrims) (A : Spec.AeadPrims)
    (seed data : List Nat) : (decryptionTranscript P X A seed data).result = Spec.decryptFile P X A seed data := by
  unfold decryptionTranscript Spec.decryptFile
  split
  · rfl
  · cases Spec.decapsulate P X seed (Spec.chunk data 4 1120)
    · rfl
    · exact open_transcript ..

private theorem reject_empty (j : Journal) (e : Spec.FileError) :
    Delivered j (.reject e) (.Err (errOf e)) j := by
  simpa [Transcript.reject, Journal.append] using (Delivered.reject (j := j) (t := .reject e) e rfl)

variable {D : Type} {d : Device D} (M : DeviceModel d)

/-- Deterministic streaming encryption, including a partially written header
    or chunk on a writer error. No usize bound on the total input or output. -/
theorem encrypt_derand_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A) (pk : hybrid.PublicKey) (eseed : Array U8 64#usize)
    (io : D) (hf : (M.journal io).fault = none) (hb : WithinCounter .Seal 0 (M.input io).length) :
    encrypt_derand d pk eseed io ⦃ r io' => Delivered (M.journal io) (encryptionTranscript
      (Spec.encryptFile P X A (abytes pk.ek ++ abytes pk.x) (abytes eseed) (M.input io))) r (M.journal io') ⦄ := by
  unfold encrypt_derand Spec.encryptFile
  step with encapsulate_derand_spec P hP X hX pk eseed as ⟨r, hr⟩
  rcases hE : Spec.encapsulateDerand P X (abytes pk.ek ++ abytes pk.x) (abytes eseed) with _ | ⟨ss', enc'⟩ <;>
    rw [hE] at hr <;> rcases r with ⟨ss, enc⟩ | e <;> simp only [ResRel] at hr
  · simp only [WP.spec_ok, WP.uncurry', encryptionTranscript, hr]
    exact reject_empty (M.journal io) .invalidKey
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    simp only [encryptionTranscript]
    step*
    step with M.write io s hf as ⟨wr, io1, hi, hw⟩
    have hheader : bvals s = Spec.magic ++ abytes enc := by rw [s_post, bvals_to_slice, header_post]
    rw [hheader] at hw
    cases wr with
    | Err e =>
      obtain ⟨p, tail, hp, hj⟩ := hw
      step*
      rw [hj]
      apply Delivered.ioError _ p (tail ++ Spec.sealChunks A (Spec.payloadKey P (abytes ss))
        (P.H (Spec.magic ++ abytes enc)) 0 (M.input io))
      simp [Transcript.success, hp, List.append_assoc]
    | Ok _ =>
      simp only []
      step as ⟨s1, s1_post⟩
      step with hP.h s1 as ⟨aad, ha⟩
      step with chunks_spec M .Seal A hA key aad io1 (by rw [hw]; exact hf) (by rw [hi]; exact hb) as ⟨pair, hc⟩
      obtain ⟨res, io2⟩ := pair
      step*
      rw [hw, seal_transcript, key_post, ha, s1_post, bvals_to_slice, header_post, hi] at hc
      exact Delivered.prepend _ hc

/-- Public streaming encryption for every RNG outcome, including failure
    before the first read or write. -/
theorem encrypt_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A) (pk : hybrid.PublicKey) (io : D)
    (hf : (M.journal io).fault = none) (hb : WithinCounter .Seal 0 (M.input io).length)
    (success : Bool) (eseed : Array U8 64#usize)
    (ho : primitives.random_fill (Array.repeat 64#usize 0#u8) = ok (success, eseed)) :
    encrypt d pk io ⦃ r io' => match success with
      | false => r = core.result.Result.Err Error.Rng ∧ io' = io
      | true => Delivered (M.journal io) (encryptionTranscript
          (Spec.encryptFile P X A (abytes pk.ek ++ abytes pk.x) (abytes eseed) (M.input io))) r (M.journal io') ⦄ := by
  simp only [encrypt, ho, bind_ok, uncurry_apply_pair]
  cases success <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  · step*
  · simp only [Aeneas.Std.bind_assoc]
    step with encrypt_derand_spec M P hP X hX A hA pk eseed io hf hb as ⟨out, hr⟩
    obtain ⟨res, io1⟩ := out
    simp only [uncurry_apply_pair, bind_ok]
    step*

/-- Streaming decryption agrees with decryptFile. The transcript further
    specifies the bytes already accepted by the writer on every failure. -/
theorem decrypt_spec (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A) (sk : hybrid.SecretKey) (seed : List Nat)
    (hsk : SKOf P X sk seed) (io : D) (hf : (M.journal io).fault = none)
    (hb : WithinCounter .Open 0 ((M.input io).drop Spec.headerLen).length) :
    decrypt d sk io ⦃ r io' => let t := decryptionTranscript P X A seed (M.input io)
      t.result = Spec.decryptFile P X A seed (M.input io) ∧ Delivered (M.journal io) t r (M.journal io') ⦄ := by
  apply WP.spec_mono (P₀ := WP.uncurry' fun r io' => Delivered (M.journal io)
    (decryptionTranscript P X A seed (M.input io)) r (M.journal io') ) _ (fun ⟨r, io'⟩ h =>
      ⟨decryptionTranscript_result .., h⟩)
  unfold decrypt
  step as ⟨s, back, hs, hback⟩
  step with read_full_spec M io s hf as ⟨r, io1, t, hfill⟩
  obtain ⟨ht, hr⟩ := hfill
  have hlen : s.length = 1124 := by change s.val.length = _; rw [hs, len_arr]; rfl
  rw [hlen] at ht hr
  cases r with
  | Err e =>
    simp only [WP.spec_ok, WP.uncurry']
    rw [hr]; exact Delivered.before ..
  | Ok n =>
    obtain ⟨hj, hn, hbytes, hi⟩ := hr
    step with HEADER_LEN_spec as ⟨l, hl⟩
    by_cases heq : n = l
    · have hfull : 1124 ≤ (M.input io).length := by rw [heq, hl] at hn; omega
      have hhead : abytes (back t) = (M.input io).take 1124 := by
        rw [hback, abytes_from_slice _ _ ht]
        rw [heq, hl, List.take_of_length_le (by rw [bvals_length]; exact ht.le)] at hbytes
        exact hbytes
      simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false]
      step*
      all_goals
        have hm : s2.val = s3.val ↔ (M.input io).take 4 = Spec.magic := by
          rw [← bvals_inj, bvals_slice' _ s2 _ _ s2_post, hhead, s3_post, bvals_to_slice, abytes_magic]
          simp [Spec.chunk, List.take_take]
      case h2 =>
        have hbad : (M.input io).take 4 ≠ Spec.magic := fun h => ‹¬b = true› (b_post.mpr (hm.mpr h))
        simp [decryptionTranscript, hbad, hj]
        exact reject_empty _ .format
      all_goals
        have hgood : ¬((M.input io).length < Spec.headerLen ∨ (M.input io).take 4 ≠ Spec.magic) :=
          not_or.mpr ⟨Nat.not_lt.mpr hfull, fun hn => hn (hm.mp (b_post.mp ‹b = true›))⟩
        have l5 : s5.val.length = 1120 := by
          rw [s5_post, hl]; simp [List.slice, Array.val_to_slice]
        have henc : abytes (to_slice_mut_back1 s6) = Spec.chunk (M.input io) 4 1120 := by
          rw [to_slice_mut_back1_post, copy_fresh s4 s6 s5 s4_post s6_post l5,
            bvals_slice' _ s5 _ _ s5_post, hhead, hl]
          simp [Spec.chunk, List.drop_take]
        rw [henc] at r1_post
        simp only [decryptionTranscript, hgood, ite_false]
      · step with hP.h s7 as ⟨aad, ha⟩
        step with chunks_spec M .Open A hA key aad io1 (by rw [hj]; exact hf)
          (by rw [hi]; exact hb) as ⟨res, io2, hc⟩
        step*
        rw [hj, key_post, ha, s7_post, bvals_to_slice, hhead, hi] at hc
        rw [‹r1 = core.result.Result.Ok ss›] at r1_post
        cases hx : Spec.decapsulate P X seed (Spec.chunk (M.input io) 4 1120) <;> simp [hx, ResRel] at r1_post
        rwa [← r1_post]
      · rw [‹r1 = core.result.Result.Err e›] at r1_post
        cases hx : Spec.decapsulate P X seed (Spec.chunk (M.input io) 4 1120) <;> simp [hx, ResRel] at r1_post
        rw [r1_post, hj]; exact reject_empty _ .invalidKey
    · have hshort : (M.input io).length < Spec.headerLen := by
        have hne : n.val ≠ l.val := fun h => heq (UScalar.eq_of_val_eq h)
        unfold Spec.headerLen; omega
      simp [heq, decryptionTranscript, hshort, hj]
      exact reject_empty _ .format

end qum.stream_core
