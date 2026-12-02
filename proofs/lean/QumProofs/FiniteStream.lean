import QumProofs.StreamFile

open Aeneas Aeneas.Std Result
namespace qum.stream_core

/-- A concrete, fault-free device. Positive schedule entries cap successive
    reads; a zero entry interrupts a read. After the schedule ends the reader
    fills each request or reports EOF. Neither list is bounded by usize. -/
structure FiniteStream where
  remaining : List U8
  schedule : List Nat
  written : List Nat := []
  flushes : Nat := 0

namespace FiniteStream

private def part (i : FiniteStream) (s : Slice U8) (limit : Nat) : Slice U8 :=
  .from (i.remaining.take (min s.length limit)) (by
    have hs : s.length ≤ Usize.max := s.property
    simp only [List.length_take]; omega)

private def readBytes (i : FiniteStream) (s : Slice U8) (limit : Nat) (rest : List Nat) :=
  let p := part i s limit
  ok (ReadStep.Count p.len, { i with remaining := i.remaining.drop p.length, schedule := rest },
    s.setSlice! 0 p.val)

def device : Device FiniteStream where
  read i s := match i.schedule with
    | [] => readBytes i s s.length []
    | 0 :: rest => ok (.Interrupted, { i with schedule := rest }, s)
    | (n+1) :: rest => readBytes i s (n+1) rest
  write i s := ok (.Ok (), { i with written := i.written ++ bvals s })
  flush i := ok (.Ok (), { i with flushes := i.flushes + 1 })

private def log (i : FiniteStream) : Journal := ⟨i.written, none, i.flushes⟩

private theorem readBytes_ok (i : FiniteStream) (s : Slice U8) (limit : Nat) (rest : List Nat)
    (hs : 0 < s.length) (hl : 0 < limit) (hr : rest.length ≤ i.schedule.length) :
    let p := part i s limit
    p.len.val ≤ s.length ∧ p.len.val ≤ i.remaining.length ∧
      (bvals (s.setSlice! 0 p.val)).take p.len.val = (i.remaining.take p.len.val).map (·.val) ∧
      (p.len.val = 0 → i.remaining = []) ∧ (0 < p.len.val →
        (i.remaining.drop p.length).length + rest.length < i.remaining.length + i.schedule.length) := by
  dsimp only
  set p := part i s limit
  have hp : p.val = i.remaining.take (min s.length limit) := by simp [p, part]
  have hn : p.len.val = min (min s.length limit) i.remaining.length := by
    change p.val.length = _; rw [hp, List.length_take]
  have hnval : p.val.length = min (min s.length limit) i.remaining.length := hn
  have hple : p.val.length ≤ s.val.length := by change p.len.val ≤ s.length; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · simp only [bvals, Slice.setSlice!, Slice.from_val, Slice.len_val]
    change ((s.val.setSlice! 0 p.val).map (·.val)).take p.val.length = _
    simp only [List.setSlice!, List.take_zero, Nat.sub_zero, Nat.min_eq_left hple,
      List.take_length, List.nil_append, Nat.zero_add, ← List.map_take, List.take_append_length]
    rw [hp, show p.length = min (min s.length limit) i.remaining.length from hn]
    exact congrArg (List.map _) List.take_eq_take_min
  · intro hz
    apply List.length_eq_zero_iff.mp
    omega
  · intro hpos
    rw [List.length_drop]
    change 0 < p.val.length at hpos
    change i.remaining.length - p.val.length + _ < _
    omega

def model : DeviceModel device where
  input i := i.remaining.map (·.val)
  journal := log
  rank i := i.remaining.length + i.schedule.length
  read i s _ hs := by
    simp only [device]
    cases he : i.schedule with
    | nil =>
      have h := readBytes_ok i s s.length [] hs hs (by simp)
      simpa [readBytes, log, List.map_drop, List.map_take, he] using h
    | cons n rest =>
      cases n with
      | zero => simp [log]
      | succ n =>
        have h := readBytes_ok i s (n+1) rest hs (by omega) (by simp [he])
        simpa [readBytes, log, List.map_drop, List.map_take, he] using h
  write _ _ _ := by simp [device, log, Journal.append]
  flush _ _ := by simp [device, log, Journal.flushed]

/-- With a concrete finite reader and writer the I/O-error branch is
    impossible. The status, bytes and successful flush count are determined. -/
def Exact (t : Transcript) (r : Status) (o : FiniteStream) :=
  o.written = t.bytes ∧ match t.error with
  | some e => r = .Err (errOf e) ∧ o.flushes = 0
  | none => r = .Ok () ∧ o.flushes = 1

private theorem exact_of_delivered {t : Transcript} {r : Status} {o : FiniteStream}
    (h : Delivered ⟨[], none, 0⟩ t r (log o)) : Exact t r o := by
  generalize he : log o = j at h
  cases h with
  | success ht =>
    exact ⟨congrArg Journal.bytes he, by simp [ht]; exact congrArg Journal.flushes he⟩
  | reject e ht =>
    exact ⟨congrArg Journal.bytes he, by simp [ht]; exact congrArg Journal.flushes he⟩
  | ioError =>
    have := congrArg Journal.fault he
    contradiction

theorem encrypt_finite (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A) (pk : hybrid.PublicKey) (eseed : Array U8 64#usize)
    (data : List U8) (schedule : List Nat) (hb : data.length / 65536 < 2^64) :
    encrypt_derand device pk eseed ⟨data, schedule, [], 0⟩ ⦃ r o => Exact (encryptionTranscript
      (Spec.encryptFile P X A (abytes pk.ek ++ abytes pk.x) (abytes eseed) (data.map (·.val)))) r o ⦄ := by
  apply WP.spec_mono (encrypt_derand_spec model P hP X hX A hA pk eseed _ rfl (by
    change 0 + (data.map (·.val)).length / 65536 < 2^64
    simpa using hb))
  exact fun ⟨_, _⟩ h => exact_of_delivered h

theorem decrypt_finite (P : Spec.Prims) (hP : PrimsOK P) (X : Spec.XPrims) (hX : XPrimsOK X)
    (A : Spec.AeadPrims) (hA : AeadOK A) (sk : hybrid.SecretKey) (seed : List Nat)
    (hsk : SKOf P X sk seed) (data : List U8) (schedule : List Nat)
    (hb : (data.length - 1124) / 65552 < 2^64) :
    decrypt device sk ⟨data, schedule, [], 0⟩ ⦃ r o =>
      let t := decryptionTranscript P X A seed (data.map (·.val))
      t.result = Spec.decryptFile P X A seed (data.map (·.val)) ∧ Exact t r o ⦄ := by
  apply WP.spec_mono (decrypt_spec model P hP X hX A hA sk seed hsk _ rfl (by
    change 0 + ((data.map (·.val)).drop 1124).length / 65552 < 2^64
    simpa using hb))
  exact fun ⟨_, _⟩ h => ⟨h.1, exact_of_delivered h.2⟩

end FiniteStream
end qum.stream_core
