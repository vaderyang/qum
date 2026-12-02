import QumProofs.StreamIO

open Aeneas Aeneas.Std Result
namespace qum.stream_core

/-- Bytes written before normal completion or a format error. For opening,
    each segment comes from a successful AEAD.Open at the specified nonce. -/
structure Transcript where
  bytes : List Nat
  error : Option Spec.FileError

def Transcript.success (p : List Nat) : Transcript := ⟨p, none⟩
def Transcript.reject (e : Spec.FileError) : Transcript := ⟨[], some e⟩
def Transcript.prepend (p : List Nat) (t : Transcript) : Transcript := ⟨p ++ t.bytes, t.error⟩

def Transcript.result (t : Transcript) : Except Spec.FileError (List Nat) :=
  match t.error with
  | none => .ok t.bytes
  | some e => .error e

/-- With working I/O, all specified bytes are written, including the exact
    authenticated prefix on rejection. With an I/O fault, the actual error is
    returned and only a prefix of those bytes can have reached the writer. -/
inductive Delivered (j : Journal) (t : Transcript) : Status → Journal → Prop where
  | success (h : t.error = none) : Delivered j t (.Ok ()) ((j.append t.bytes).flushed)
  | reject (e : Spec.FileError) (h : t.error = some e) :
      Delivered j t (.Err (errOf e)) (j.append t.bytes)
  | ioError (e : IOError) (p tail : List Nat) (h : t.bytes = p ++ tail) :
      Delivered j t (.Err (.Io e)) ((j.append p).failed e)

theorem Delivered.prepend {j j' : Journal} {t : Transcript} {r : Status} (p : List Nat)
    (h : Delivered (j.append p) t r j') : Delivered j (t.prepend p) r j' := by
  cases h with
  | success h => simpa [Journal.append, Transcript.prepend] using
      (Delivered.success (j := j) (t := t.prepend p) h)
  | reject e h => simpa [Journal.append, Transcript.prepend] using
      (Delivered.reject (j := j) (t := t.prepend p) e h)
  | ioError e q tail he => simpa [Journal.append] using
      (Delivered.ioError (j := j) (t := t.prepend p) e (p ++ q) tail (by simp [Transcript.prepend, he]))

theorem Delivered.before (j : Journal) (t : Transcript) (e : IOError) :
    Delivered j t (.Err (.Io e)) (j.failed e) := by
  simpa [Journal.append] using Delivered.ioError (j := j) (t := t) e [] t.bytes (by simp)

def width : Mode → Nat
  | .Seal => Spec.chunkLen
  | .Open => Spec.chunkLen + Spec.tagLen

def block (mode : Mode) (A : Spec.AeadPrims) (key aad : List Nat)
    (i : Nat) (last : Bool) (b : List Nat) : Option (List Nat) :=
  match mode with
  | .Seal => some (A.Seal key (Spec.nonce i last) aad b)
  | .Open => if b.length < Spec.tagLen then none else A.Open key (Spec.nonce i last) aad b

theorem width_pos (mode : Mode) : 0 < width mode := by cases mode <;> decide

/-- Walk the input until the first rejected block or the authenticated short
    final block. In particular no bytes from a rejected block are included. -/
def chunkTranscript (m : Mode) (A : Spec.AeadPrims) (key aad : List Nat)
    (i : Nat) (data : List Nat) : Transcript :=
  let last := data.length < width m
  match block m A key aad i last (data.take (width m)) with
  | none => .reject .decryption
  | some p =>
    if last then .success p
    else (chunkTranscript m A key aad (i+1) (data.drop (width m))).prepend p
termination_by data.length
decreasing_by have := width_pos m; simp; omega

theorem seal_transcript (A : Spec.AeadPrims) (key aad : List Nat) (i : Nat) (data : List Nat) :
    chunkTranscript .Seal A key aad i data = .success (Spec.sealChunks A key aad i data) := by
  rw [chunkTranscript, Spec.sealChunks]
  by_cases hl : data.length < Spec.chunkLen
  · simp [width, block, hl, List.take_of_length_le (Nat.le_of_lt hl)]
  · simp [width, block, hl, seal_transcript A key aad (i+1) (data.drop Spec.chunkLen),
      Transcript.prepend, Transcript.success]
termination_by data.length
decreasing_by simp [Spec.chunkLen] at *; omega

theorem open_transcript (A : Spec.AeadPrims) (key aad : List Nat) (i : Nat) (data : List Nat) :
    (chunkTranscript .Open A key aad i data).result =
      match Spec.openChunks A key aad i data with
      | none => .error .decryption
      | some p => .ok p := by
  rw [chunkTranscript, Spec.openChunks]
  by_cases ht : data.length < Spec.tagLen
  · have hl : data.length < width .Open := by simp [width, Spec.chunkLen, Spec.tagLen] at *; omega
    simp [block, List.take_of_length_le hl.le, ht, Transcript.result, Transcript.reject]
  by_cases hl : data.length < Spec.chunkLen + Spec.tagLen
  · simp only [width, hl, decide_true, List.take_of_length_le hl.le, block, ht, ite_false, ite_true]
    cases A.Open key (Spec.nonce i true) aad data <;> rfl
  · have htag : ¬(data.take (Spec.chunkLen + Spec.tagLen)).length < Spec.tagLen := by
      simp [Spec.chunkLen, Spec.tagLen] at *; omega
    simp only [block, htag, ite_false, width, hl, decide_false, ht]
    cases A.Open key (Spec.nonce i false) aad (data.take (Spec.chunkLen + Spec.tagLen)) with
    | none => rfl
    | some p =>
      have ih := open_transcript A key aad (i+1) (data.drop (Spec.chunkLen + Spec.tagLen))
      generalize hx : chunkTranscript .Open A key aad (i+1) (data.drop (Spec.chunkLen + Spec.tagLen)) = t at *
      cases t with
      | mk bs err =>
        cases hs : Spec.openChunks A key aad (i+1) (data.drop (Spec.chunkLen + Spec.tagLen)) <;>
          cases err <;> simp_all [Transcript.result, Transcript.prepend]
termination_by data.length
decreasing_by simp [Spec.chunkLen, Spec.tagLen] at *; omega

private theorem block_len_spec (m : Mode) : m.block_len ⦃ l => l.val = width m ⦄ := by
  cases m <;> unfold Mode.block_len <;> step* <;> simp_all [width, Spec.chunkLen, Spec.tagLen, TAG_LEN_val]; scalar_tac

private theorem transform_spec (m : Mode) (A : Spec.AeadPrims) (hA : AeadOK A)
    (k a : Array U8 32#usize) (counter : U64) (last : Bool) (s : Slice U8)
    (hs : s.length ≤ width m) : m.transform k a counter last s ⦃ o =>
      o.map vbytes = block m A (abytes k) (abytes a) counter.val last (bvals s) ⦄ := by
  cases m with
  | Seal =>
    unfold Mode.transform
    step with seal_chunk_spec A hA k a counter last s hs as ⟨v, hv⟩
    simp [block, hv]
  | Open =>
    unfold Mode.transform block
    have h : s.len < format.TAG_LEN ↔ (bvals s).length < Spec.tagLen := by
      change s.length < format.TAG_LEN.val ↔ _
      simp [TAG_LEN_val, Spec.tagLen, bvals_length, Slice.length]
    simp only []
    by_cases hslen : s.len < format.TAG_LEN
    · simp [hslen, h.mp hslen]
    · simp only [hslen, ite_false, show ¬(bvals s).length < Spec.tagLen from fun h' => hslen (h.mpr h')]
      exact open_chunk_spec A hA k a counter last s hs

private theorem checked_next (i : U64) (h : i.val + 1 < 2^64) :
    ∃ j, i.checked_add 1#u64 = some j ∧ j.val = i.val + 1 := by
  have hh := U64.checked_add_bv_spec i 1#u64
  cases he : i.checked_add 1#u64 with
  | none => rw [he] at hh; simp [U64.max, U64.numBits] at hh; omega
  | some j => rw [he] at hh; exact ⟨j, rfl, hh.2.1⟩

/-- Plaintext or ciphertext yet to be processed contains fewer full blocks
    than there are counter values left. A short final block may use u64::MAX. -/
def WithinCounter (m : Mode) (i length : Nat) := i + length / width m < 2^64

private theorem counter_step {m : Mode} {i n : Nat} (h : WithinCounter m i n) (hn : width m ≤ n) :
    i+1 < 2^64 ∧ WithinCounter m (i+1) (n-width m) := by
  unfold WithinCounter at *
  rw [Nat.div_eq_sub_div (width_pos m) hn] at h
  have := Nat.zero_le ((n - width m) / width m)
  omega

variable {D : Type} {d : Device D} (M : DeviceModel d)

private theorem chunks_loop_spec (m : Mode) (A : Spec.AeadPrims) (hA : AeadOK A)
    (k a : Array U8 32#usize) (io : D) (len : Usize) (buf : alloc.vec.Vec U8) (i : U64)
    (hlen : len.val = width m) (hbuf : buf.length = len.val) (hf : (M.journal io).fault = none)
    (hbound : WithinCounter m i.val (M.input io).length) :
    chunks_loop d m k a io len buf i ⦃ io' _ r => Delivered (M.journal io)
      (chunkTranscript m A (abytes k) (abytes a) i.val (M.input io)) r (M.journal io') ⦄ := by
  unfold chunks_loop
  simp only [alloc.vec.Vec.deref_mut, lift]
  step with read_full_spec M io buf.slice hf as ⟨r, io1, t, hfill⟩
  obtain ⟨ht, hr⟩ := hfill
  have hl : buf.slice.length = len.val := hbuf
  rw [hl] at ht hr
  cases r with
  | Err e => simp only [WP.spec_ok, WP.uncurry']; rw [hr]; exact Delivered.before ..
  | Ok n =>
    obtain ⟨hj, hn, hbytes, hi⟩ := hr
    have hnt : n.val ≤ t.length := by omega
    simp only []
    step with alloc.vec.Vec.index_Range_spec ⟨t⟩ ⟨0#usize, n⟩ (by simp) hnt as ⟨s, hs, hsl⟩
    have hsb : bvals s = (M.input io).take (width m) := by
      rw [← hlen, ← hbytes]
      simp only [bvals, hs, List.slice, List.drop_zero, List.map_take]
      rfl
    have heq : decide (n < len) = decide ((M.input io).length < width m) := by
      change decide (n.val < len.val) = _
      by_cases h : (M.input io).length < width m
      · simp [h, show n.val < len.val by omega]
      · simp [h, show ¬n.val < len.val by omega]
    have hslen : s.length = n.val := by simpa using hsl
    step with transform_spec m A hA k a i (n < len) s (by omega) as ⟨o, ho⟩
    rw [heq, hsb] at ho
    rw [chunkTranscript, ← ho]
    cases o with
    | none =>
      simpa [hj, Journal.append, Transcript.reject, errOf] using
        (Delivered.reject (j := M.journal io) (t := Transcript.reject .decryption) .decryption rfl)
    | some bytes =>
      step with M.write io1 (alloc.vec.Vec.deref bytes) (by rw [hj]; exact hf) as ⟨wr, io2, hi2, hw⟩
      rw [bvals_deref, hj] at hw
      apply WP.spec_bind (Pₘ := fun _ => True)
      · cases m <;> simp [primitives.wipe_vec]
      intro _ _
      simp only [Option.map_some]
      cases wr with
      | Err e =>
        obtain ⟨p, tail, hp, hw⟩ := hw
        simp only [WP.spec_ok, WP.uncurry']
        rw [hw]
        split
        · exact Delivered.ioError e p tail hp
        · apply Delivered.ioError e p (tail ++ (chunkTranscript m A (abytes k) (abytes a) (i.val+1)
              ((M.input io).drop (width m))).bytes)
          simp only [Transcript.prepend, hp, List.append_assoc]
      | Ok u =>
        simp only []
        by_cases hlast : n < len
        · have hl' : (M.input io).length < width m := by simpa [hlast] using heq.symm
          simp only [hlast, hl', ite_true]
          step with M.flush io2 (by rw [hw]; exact hf) as ⟨fr, io3, hfr⟩
          cases fr with
          | Ok _ =>
            simp only [WP.spec_ok, WP.uncurry']
            rw [hfr, hw]; exact Delivered.success rfl
          | Err e =>
            simp only [WP.spec_ok, WP.uncurry']
            rw [hfr, hw]; exact Delivered.ioError _ _ [] (by simp [Transcript.success])
        · have hl' : ¬(M.input io).length < width m := by simpa [hlast] using heq.symm
          have hstep := counter_step hbound (Nat.le_of_not_lt hl')
          obtain ⟨next, hnext, hv⟩ := checked_next i hstep.1
          simp only [hlast, hl', ite_false, hnext, core.option.Option.expect, ofOption]
          have hid : M.input io2 = (M.input io).drop (width m) := by rw [hi2, hi, hlen]
          step with chunks_loop_spec m A hA k a io2 len ⟨t⟩ next hlen ht
            (by rw [hw]; exact hf) (by rw [hv, hid, List.length_drop]; exact hstep.2)
            as ⟨io3, buf3, r3, hrec⟩
          rw [hw, hid, hv] at hrec
          exact Delivered.prepend _ hrec
termination_by (M.input io).length
decreasing_by rw [hid, List.length_drop]; have := width_pos m; omega

theorem chunks_spec (m : Mode) (A : Spec.AeadPrims) (hA : AeadOK A)
    (k a : Array U8 32#usize) (io : D) (hf : (M.journal io).fault = none)
    (hbound : WithinCounter m 0 (M.input io).length) :
    chunks d m k a io ⦃ r io' => Delivered (M.journal io)
      (chunkTranscript m A (abytes k) (abytes a) 0 (M.input io)) r (M.journal io') ⦄ := by
  unfold chunks
  step with block_len_spec m as ⟨len, hl⟩
  step with alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 len rfl as ⟨buf, _, hb⟩
  step with chunks_loop_spec M m A hA k a io len buf 0#u64 hl hb hf hbound as ⟨io1, buf1, r, hr⟩
  cases m <;> simpa [primitives.wipe_vec] using hr

end qum.stream_core
