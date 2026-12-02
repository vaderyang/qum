import QumProofs.RecordSpec
import QumProofs.Aead

namespace QumV3

private theorem decoded_length (n : Nat) (hn : n ≤ 65536) :
    (u32 n).foldl (fun a b => 256*a+b) 0 = n := by
  simp [u32]; omega

private def recordBytes (key hh : Bytes) (i : Nat) (last : Bool) (msg : Bytes) :=
  u32 msg.length ++ RFC8439.sealAEAD key (Spec.nonce i last) (hh ++ u32 msg.length) msg

private theorem open_one (key hh msg rest : Bytes) (i : Nat) (last : Bool)
    (hframe : frame i msg.length = some last) :
    openRecords key hh i (recordBytes key hh i last msg ++ rest) =
      if last then some ⟨msg,[recordBytes key hh i last msg],rest⟩ else do
        let next ← openRecords key hh (i+1) rest
        return ⟨msg ++ next.plaintext, recordBytes key hh i last msg :: next.records, next.trailer⟩ := by
  let p := u32 msg.length
  let c := RFC8439.sealAEAD key (Spec.nonce i last) (hh ++ p) msg
  have hp : p.length = 4 := rfl
  have hc : c.length = msg.length+16 := RFC8439.aeadCorrect.seal_len ..
  have hl : msg.length ≤ 65536 := by
    unfold frame at hframe
    split at hframe <;> simp_all
  have hlen : (p++c++rest).length ≥ 20 := by simp only [List.length_append,hp,hc]; omega
  have hwidth : msg.length+20 ≤ (p++c++rest).length := by simp only [List.length_append,hp,hc]; omega
  have hpre : (p++c++rest).take 4 = p := by rw [List.append_assoc,←hp,List.take_left]
  have hct : ((p++c++rest).drop 4).take (msg.length+16) = c := by rw [List.append_assoc,←hp,List.drop_left,←hc,List.take_left]
  have hw : (p++c).length = msg.length+20 := by simp [hp,hc]; omega
  have hop : RFC8439.openAEAD key (Spec.nonce i last) (hh++p) c = some msg := RFC8439.aeadCorrect.open_seal ..
  change openRecords key hh i (p++c++rest) = _
  rw [openRecords.eq_def]
  simp only [show ¬(p++c++rest).length < 20 by omega, ↓reduceDIte, hpre,
    show p.foldl (fun a b => 256*a+b) 0 = msg.length from decoded_length _ hl, hframe,
    hct, ←hw, List.take_left, List.drop_left]
  cases last <;> simp [guard,hop] <;> rfl

/-- A finite sealed payload recovers the plaintext and every exact record in order.
    The parser leaves precisely the caller-supplied trailer, including at empty finals. -/
theorem open_sealed_records (key hh data tail : Bytes) (i : Nat) (rs : List Bytes)
    (hs : sealRecords key hh i data = some rs) :
    openRecords key hh i (rs.flatten ++ tail) = some ⟨data,rs,tail⟩ := by
  rw [sealRecords.eq_def] at hs
  unfold sealRecord at hs
  cases hf : frame i (data.take 65536).length with
  | none => rw [hf] at hs; simp at hs
  | some last =>
    rw [hf] at hs
    have hbool : last = decide ((data.take 65536).length < 65536) := by
      unfold frame at hf
      split at hf <;> simp_all
    by_cases h : data.length < 65536
    · have ht : data.take 65536 = data := List.take_of_length_le (by omega)
      have hlast : last = true := by rw [hbool,ht]; simp [h]
      rw [hlast,ht] at hs hf
      simp only [Option.bind_eq_bind,Option.bind,pure, h,↓reduceIte,Option.some.injEq] at hs
      subst rs
      simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,ite_true,recordBytes] using
        (open_one key hh data tail i true hf)
    · have hlen : (data.take 65536).length = 65536 := by simp; omega
      have hlast : last = false := by rw [hbool,hlen]; rfl
      rw [hlast] at hs hf
      cases htail : sealRecords key hh (i+1) (data.drop 65536) with
      | none => simp [h,htail] at hs
      | some more =>
        simp only [Option.bind_eq_bind,Option.bind,pure,h,↓reduceIte,htail,Option.some.injEq] at hs
        subst rs
        change openRecords key hh i ((recordBytes key hh i false (data.take 65536) :: more).flatten ++ tail) = _
        rw [List.flatten_cons,List.append_assoc,open_one key hh (data.take 65536) (more.flatten++tail) i false hf]
        rw [open_sealed_records key hh (data.drop 65536) tail (i+1) more htail]
        simp [recordBytes]
termination_by data.length
decreasing_by simp_all; omega

end QumV3
