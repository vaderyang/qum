import QumProofs.FragmentedInput
import QumProofs.Records
import QumProofs.RecordInputs
import QumProofs.HeaderBounds
import QumProofs.ChaChaAead
open Aeneas Aeneas.Std Result

namespace qum.v3

private def widthOf (raw : List Nat) := (raw.take 4).foldl (fun a b => 256*a+b) 0

private theorem fourAsFold (s : Slice U8) (h : s.length = 4) :
    keys.wire.fourAt s 0 = (bvals s).foldl (fun a b => 256*a+b) 0 := by
  obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp h
  change 256*(256*(256*s.val[0]!.val+s.val[1]!.val)+s.val[2]!.val)+s.val[3]!.val = _
  simp [he,bvals]

def authenticatedAt (k : envelope.HeaderKey) (index : U32) (raw pt : List Nat) (last : Bool) : Prop :=
  QumV3.frame index.val (widthOf raw) = some last ∧
  20 + widthOf raw ≤ raw.length ∧
  RFC8439.openAEAD (abytes k.payload) (Spec.nonce index.val last) (abytes k.hash ++ raw.take 4)
      ((raw.drop 4).take (widthOf raw+16)) = some pt

/-- A record can change the sink only by delivering bytes opened under the
    admitted index, exact wire prefix and ciphertext. The signed transcript and
    remaining input advance by the same record on success. -/
theorem read_record_authenticated {I S D : Type} (input : Input I) (delivery : Delivery D S)
    (M : FiniteInput input) (out : S → List Nat)
    (send : ∀ (s : S) (pt : Slice U8), delivery.deliver s pt ⦃ r s' => match r with
      | .Ok _ => out s' = out s ++ bvals pt
      | .Err _ => ∃ pref tail, bvals pt = pref ++ tail ∧ out s' = out s ++ pref ⦄)
    (k : envelope.HeaderKey) (idx : U32) (signed : Bool) (hash : keccak.Sha3State)
    (buf : Slice U8) (i : I) (sink : S) (history : List Nat) (hh : hash.Represents history)
    (hb : buf.length = 65552) (hf : M.fault i = none) :
    read_record input delivery k idx signed hash buf i sink ⦃ r h t i' sink' =>
      t.length = buf.length ∧
      match r with
      | .Ok last => ∃ pt, authenticatedAt k idx (M.remaining i) pt last ∧ out sink' = out sink ++ pt ∧
          M.fault i' = none ∧ M.remaining i' = (M.remaining i).drop (20+widthOf (M.remaining i)) ∧
          h.Represents (if signed then history ++ (M.remaining i).take (20+widthOf (M.remaining i)) else history)
      | .Err _ => out sink' = out sink ∨ ∃ last pt pref tail,
          authenticatedAt k idx (M.remaining i) pt last ∧ pt = pref ++ tail ∧ out sink' = out sink ++ pref ⦄ := by
  unfold read_record
  step as ⟨s,back,hs,hback⟩
  have hs4 : s.length = 4 := by simp [Slice.length,hs]
  step with exact_fragmented M i s hf as ⟨r,i1,s1,hl1,h1⟩
  cases r <;> simp only [WP.spec_ok]
  case Err e => exact ⟨rfl, Or.inl rfl⟩
  case Ok u =>
    obtain ⟨hf1,hraw,hprefix,hi1⟩ := h1
    let pre := back s1
    have hpre : abytes pre = (M.remaining i).take 4 := by
      have len₁ : s1.val.length = (4#usize).val := hl1.trans hs4
      simpa only [pre,hback,abytes,Array.from_slice_val _ _ len₁,hs4,bvals] using hprefix
    simp only [lift,bind_ok]
    step with keys.wire.four_at_spec (back s1).to_slice 0#usize (by simp) as ⟨len,hlen⟩
    have hwire : len.val = widthOf (M.remaining i) :=
      hlen.trans ((fourAsFold pre.to_slice (by simp)).trans (by simp [bvals_to_slice,hpre,widthOf]))
    step with frame_spec as ⟨fr,hfr⟩
    cases fr <;> simp only [WP.spec_ok]
    case Err e => exact ⟨rfl,Or.inl rfl⟩
    case Ok last =>
      have maxLen : len.val ≤ 65536 := by
        unfold QumV3.frame at hfr; split at hfr <;> simp_all
      have widen : (UScalar.cast .Usize len).val = len.val := by
        apply UScalar.cast_val_mod_pow_greater_numBits_eq
        cases System.Platform.numBits_eq <;> simp [*]
      step as ⟨size,hsize⟩
      step as ⟨part,put,hpart,hpartlen,hput⟩
      step with exact_fragmented M i1 part hf1 as ⟨r2,i2,ct,hct,hr2⟩
      have nct : ct.length = len.val + 16 := by scalar_tac
      have restored : (put ct).length = buf.length := by
        change (put ct).val.length = buf.val.length
        simp [hput]
      cases r2 <;> simp only [WP.spec_ok]
      case Err e => exact ⟨restored,Or.inl rfl⟩
      case Ok _ =>
        obtain ⟨nf2,hraw2,hctbytes,hi2⟩ := hr2
        have hctval : bvals ct = ((M.remaining i).drop 4).take (len.val+16) := by
          simpa only [hi1,hs4,←hct,nct] using hctbytes
        have haveWire : 20 + len.val ≤ (M.remaining i).length := by
          rw [hi1,hs4,List.length_drop] at hraw2; omega
        have suffix : M.remaining i2 = (M.remaining i).drop (20+len.val) := by
          rw [hi2,hi1,hs4,←hct,nct,List.drop_drop]; congr 1; omega
        have grow : history ++ (M.remaining i).take 4 ++ ((M.remaining i).drop 4).take (len.val+16)
              = history ++ (M.remaining i).take (20+len.val) := by
          rw [List.append_assoc,←List.take_add]; congr 2; omega
        step with nonce_spec as ⟨nonce,hn⟩
        step with record_aad_spec as ⟨aad,ha⟩
        step with chacha.open_spec k.payload nonce aad.to_slice ct (by simp) (by omega) as ⟨result,hopen⟩
        cases result <;> simp only [WP.spec_ok]
        case none => exact ⟨restored,Or.inl rfl⟩
        case some plain =>
          have opened : authenticatedAt k idx (M.remaining i) (vbytes plain) last := by
            refine ⟨hwire ▸ hfr,hwire ▸ haveWire,?_⟩
            simp only [Option.map_some,bvals_to_slice,ha,hn] at hopen
            simpa [pre,hpre,hctval,←hwire] using hopen.symm
          step with send as ⟨x,s1',hx⟩
          simp only [primitives.wipe_vec,bind_ok]
          cases x <;> simp only [WP.spec_ok]
          case Err e =>
            obtain ⟨pref,tail,hpt,hsink⟩ := hx
            exact ⟨restored,Or.inr ⟨last,_,pref,tail,opened,by simpa [bvals_deref] using hpt,hsink⟩⟩
          case Ok receipt =>
            have delivered : out s1' = out sink ++ vbytes plain := by simpa [bvals_deref] using hx
            split
            · rename_i signing
              step with keccak.sha3_update_spec hash history hh as ⟨h₁,h₁p⟩
              step with keccak.sha3_update_spec h₁ _ h₁p as ⟨h₂,h₂p⟩
              have prebytes : bvals (back s1).to_slice = (M.remaining i).take 4 := (bvals_to_slice _).trans hpre
              simp only [prebytes,hctval,grow] at h₂p
              exact ⟨restored, _,opened,delivered,nf2,hwire ▸ suffix,
                by simpa only [signing,ite_true,←hwire] using h₂p⟩
            · simp only [WP.spec_ok]
              exact ⟨restored,_,opened,delivered,nf2,hwire ▸ suffix,by simp [*]⟩


private theorem open_from_current (k : envelope.HeaderKey) (idx : U32) (raw pt : List Nat) (last : Bool)
    (ha : authenticatedAt k idx raw pt last) :
    QumV3.openRecords (abytes k.payload) (abytes k.hash) idx.val raw =
      if last then some ⟨pt,[raw.take (20+widthOf raw)],raw.drop (20+widthOf raw)⟩ else do
        let more ← QumV3.openRecords (abytes k.payload) (abytes k.hash) (idx.val+1) (raw.drop (20+widthOf raw))
        return ⟨pt ++ more.plaintext,raw.take (20+widthOf raw) :: more.records,more.trailer⟩ := by
  obtain ⟨hf,hw,ho⟩ := ha
  rw [QumV3.openRecords.eq_def]
  have width : widthOf raw+20 = 20+widthOf raw := Nat.add_comm ..
  simp only [show ¬raw.length < 20 by omega,↓reduceDIte,show (raw.take 4).foldl (fun a b => 256*a+b) 0 = widthOf raw by rfl,hf,width]
  cases last <;> simp [guard,hw,ho]

/-- A successful run of the actual record loop yields the same plaintext,
    verbatim records and unconsumed footer as the executable file-format spec,
    for any finite reader and any sink satisfying their individual I/O laws. -/
theorem read_loop_refines {I S D : Type} (input : Input I) (delivery : Delivery D S)
    (M : FiniteInput input) (out : S → List Nat)
    (send : ∀ (s : S) (pt : Slice U8), delivery.deliver s pt ⦃ r s' => match r with
      | .Ok _ => out s' = out s ++ bvals pt
      | .Err _ => ∃ pref tail, bvals pt = pref ++ tail ∧ out s' = out s ++ pref ⦄)
    (k : envelope.HeaderKey) (idx : U32) (signed : Bool) (hash : keccak.Sha3State)
    (buf : Slice U8) (i : I) (sink : S) (history : List Nat) (hh : hash.Represents history)
    (hb : buf.length = 65552) (hf : M.fault i = none) :
    read_loop_loop input delivery sink k signed hash buf i idx ⦃ r h t i' s' => t.length = 65552 ∧
      match r with
      | .Err _ => True
      | .Ok _ => ∃ p, QumV3.openRecords (abytes k.payload) (abytes k.hash) idx.val (M.remaining i) = some p ∧
          out s' = out sink ++ p.plaintext ∧ M.fault i' = none ∧ M.remaining i' = p.trailer ∧
          h.Represents (if signed then history ++ p.records.flatten else history) ⦄ := by
  unfold read_loop_loop
  step with read_record_authenticated input delivery M out send k idx signed hash buf i sink history hh hb hf
    as ⟨r,h',t,j,v,hlen,hr⟩
  have hbl : t.length = 65552 := hlen.trans hb
  cases r <;> simp only [WP.spec_ok]
  case Err e => exact ⟨hbl,trivial⟩
  case Ok last =>
    obtain ⟨pt,ha,hout,hf',hi,htrans⟩ := hr
    have hopen := open_from_current k idx (M.remaining i) pt last ha
    cases last with
    | true =>
      simp only [ite_true,WP.spec_ok] at *
      refine ⟨hbl,_,hopen,hout,hf',hi,?_⟩
      simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using htrans
    | false =>
      simp only [Bool.false_eq_true,ite_false] at *
      have limits : idx.val+1 < 2^24 := by
        have frame := ha.1
        unfold QumV3.frame at frame
        split at frame <;> simp_all [QumV3.recordLimit]; omega
      step as ⟨n,hn⟩
      step with read_loop_refines input delivery M out send k n signed h' t j v _ htrans hbl hf'
        as ⟨res,h₂,t₂,j₂,v₂,hl₂,hr₂⟩
      cases res
      case Err e => exact ⟨hl₂,trivial⟩
      case Ok _ =>
        obtain ⟨p,hp,ho,hf₂,ht,hts⟩ := hr₂
        rw [hi,hn] at hp
        rw [hp] at hopen
        simp only [Option.bind_eq_bind,Option.bind,pure] at hopen
        refine ⟨hl₂,_,hopen,?_,hf₂,ht,?_⟩
        · simp [ho,hout,List.append_assoc]
        · cases signed <;> simpa [List.append_assoc] using hts
termination_by (M.remaining i).length
decreasing_by
  rw [hi,List.length_drop]
  have := ha.2.1
  omega


theorem read_records_refines {I S D : Type} (input : Input I) (delivery : Delivery D S)
    (M : FiniteInput input) (out : S → List Nat)
    (send : ∀ (s : S) (pt : Slice U8), delivery.deliver s pt ⦃ r s' => match r with
      | .Ok _ => out s' = out s ++ bvals pt
      | .Err _ => ∃ pref tail, bvals pt = pref ++ tail ∧ out s' = out s ++ pref ⦄)
    (k : envelope.HeaderKey) (signed : Bool) (i : I) (sink : S) (hf : M.fault i = none) :
    read_records input delivery k signed i sink ⦃ r i' s' => match r with
      | .Err _ => True
      | .Ok h => ∃ p, QumV3.openRecords (abytes k.payload) (abytes k.hash) 0 (M.remaining i) = some p ∧
          out s' = out sink ++ p.plaintext ∧ M.fault i' = none ∧ M.remaining i' = p.trailer ∧
          h.Represents (QumV3.domain "QUM-v3 payload transcript" ++ (if signed then p.records.flatten else [])) ⦄ := by
  unfold read_records read_loop
  step with transcript_start_spec as ⟨h,hh⟩
  step with CHUNK_LEN_spec as ⟨chunk,hchunk⟩
  step as ⟨size,hs⟩
  step as ⟨buf,hb⟩
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut]
  step with read_loop_refines input delivery M out send k 0#u32 signed h buf.slice i sink _ hh
    (by change buf.val.length = 65552; rw [hb,List.length_replicate,hs,hchunk]) hf
    as ⟨r,h',t,j,v,_,hr⟩
  cases r <;> simp only [WP.spec_ok]
  case Err e => trivial
  case Ok u =>
    obtain ⟨p,hp,ho,hf',ht,hh'⟩ := hr
    exact ⟨p,hp,ho,hf',ht,by cases signed <;> simpa using hh'⟩

end qum.v3
