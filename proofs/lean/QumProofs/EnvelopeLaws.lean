import QumProofs.EnvelopeSpec
import QumProofs.Aead
import QumProofs.KeccakSponge

namespace QumV3

private def blank (m : Metadata) (k : Bytes) (rs : List Recipient) : Header :=
  ⟨m, commitment m.id k, rs.map (fun r => ⟨r.alg,r.enc,List.replicate 48 0⟩),
    List.replicate (64*rs.length+16) 0, []⟩

private def wrappedStanza (key c : Bytes) (p : Recipient × Nat) : Stanza :=
  let ctx := context c p.2 p.1.alg p.1.fp
  ⟨p.1.alg,p.1.enc,RFC8439.sealAEAD (wrapKey p.1.shared ctx) z12 (wrapAad ctx) key⟩

private def bodyOf (m : Metadata) (k : Bytes) (rs : List Recipient) : Header :=
  let h := blank m k rs
  {h with stanzas := rs.zipIdx.map (wrappedStanza k h.core),
          audience := RFC8439.sealAEAD (audienceKey k h.core) z12 (audienceAad h.core) (rs.flatMap (·.fp))}

private theorem flat_fp_length (rs : List Recipient) (h : ∀ r ∈ rs, r.fp.length = 64) :
    (rs.flatMap (·.fp)).length = 64*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih (fun s hs => h s (by simp [hs])),h r (by simp)]
    omega

private theorem fp_entry (rs : List Recipient) (h : ∀ r ∈ rs, r.fp.length = 64) (i : Nat) (hi : i < rs.length) :
    ((rs.flatMap (·.fp)).drop (64*i)).take 64 = rs[i].fp := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons a rs ih =>
    rw [List.flatMap_cons]
    have ha := h a (by simp)
    cases i with
    | zero => simp only [Nat.mul_zero,List.drop_zero,List.getElem_cons_zero,←ha,List.take_left]
    | succ j =>
      rw [Nat.mul_succ,Nat.add_comm,←ha,←List.drop_drop,List.drop_left,List.getElem_cons_succ]
      rw [ha]
      exact ih (fun s hs => h s (by simp [hs])) j (by simpa using hi)

private theorem fp_entries (rs : List Recipient) (h : ∀ r ∈ rs, r.fp.length = 64) :
    audienceEntries rs.length (rs.flatMap (·.fp)) = rs.map (·.fp) := by
  apply List.ext_getElem (by simp [audienceEntries])
  intro i _ hi
  simp only [audienceEntries,List.getElem_map,List.getElem_range,fp_entry _ h _ (by simpa using hi)]

private theorem desc_zip (f : Recipient → Bytes) (rs : List Recipient) (start : Nat) :
    (rs.zipIdx start).flatMap (fun p => f p.1) = rs.flatMap f := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih => simp [List.zipIdx_cons,ih]

private theorem stanza_lengths (rs : List Recipient) (k c : Bytes) (hk : k.length = 32) (start : Nat) :
    (((rs.zipIdx start).map (wrappedStanza k c)).flatMap Stanza.encode).length =
      ((rs.map (fun r => Stanza.mk r.alg r.enc (List.replicate 48 0))).flatMap Stanza.encode).length := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.zipIdx_cons,List.map_cons,List.flatMap_cons,List.length_append,ih]
    simp [wrappedStanza,Stanza.encode,RFC8439.sealAEAD,hk]

private theorem body_core (m : Metadata) (key : Bytes) (rs : List Recipient) (hk : key.length = 32)
    (hfp : ∀ r ∈ rs, r.fp.length = 64) :
    (bodyOf m key rs).core = (blank m key rs).core := by
  let c := (blank m key rs).core
  have hLen : (bodyOf m key rs).len = (blank m key rs).len := by
    simp only [bodyOf,Header.len,blank,stanza_lengths rs key _ hk,List.length_replicate,
      RFC8439.sealAEAD,List.length_append,RFC8439.crypt_length,RFC8439.tag_length,flat_fp_length rs hfp]
  have hPre : (bodyOf m key rs).preamble = (blank m key rs).preamble := by
    unfold Header.preamble
    rw [hLen]
    simp only [bodyOf,blank,List.length_map,List.length_zipIdx]
  unfold Header.core
  rw [hPre]
  apply congrArg Fips202.sha3_512
  apply congrArg (fun t => domain "QUM-v3 header core" ++ (blank m key rs).preamble ++ t)
  simp only [bodyOf,blank,List.flatMap_map]
  exact desc_zip (fun r => descriptor r.alg r.enc) rs 0


private theorem make_fields (m : Metadata) (k : Bytes) (rs : List Recipient) (h : Header)
    (made : makeHeader m k rs = some h) :
    k.length = 32 ∧ m.id.length = 32 ∧ m.sender.length = 64 ∧ (sigWidth m.sigId).isSome = true ∧
    (m.sigId = 0 → m.sender = List.replicate 64 0) ∧ 0 < rs.length ∧ rs.length ≤ 32 ∧
    (rs.map (·.fp)).Nodup ∧
    (∀ r ∈ rs, r.fp.length = 64 ∧ r.shared.length = 32 ∧ kemWidth r.alg = some r.enc.length) ∧
    h = {bodyOf m k rs with mac := headerMac k (bodyOf m k rs).body} := by
  let a := k.length == 32 && m.id.length == 32 && m.sender.length == 64 && (sigWidth m.sigId).isSome &&
    (m.sigId != 0 || m.sender == List.replicate 64 0)
  let b := !rs.isEmpty && rs.length ≤ 32 && (rs.map (·.fp)).Nodup
  let c := rs.all fun r => r.fp.length == 64 && r.shared.length == 32 && kemWidth r.alg == some r.enc.length
  let body := bodyOf m k rs
  change (do guard a; guard b; guard c; some {body with mac := headerMac k body.body}) = some h at made
  by_cases ha : a = true
  · by_cases hb : b = true
    · by_cases hc : c = true
      · simp [guard,ha,hb,hc] at made
        simp [a,b,c] at ha hb hc
        obtain ⟨hk,hi,hs,known,zero⟩ := ha
        obtain ⟨nonempty,count,nodup⟩ := hb
        refine ⟨hk,hi,hs,known,?_,?_,count,nodup,?_,made.symm⟩
        · intro he
          simpa [he] using zero
        · exact List.length_pos_iff.mpr nonempty
        · simpa only [and_assoc] using hc
      · simp [guard,ha,hb,hc] at made
    · simp [guard,ha,hb] at made
  · simp [guard,ha] at made

end QumV3

namespace QumV3

private theorem wrap_matches (k c : Bytes) (rs : List Recipient) (r : Recipient) (i : Nat)
    (hi : rs[i]? = some r) (decap : Bytes → Option Bytes) (hk : decap r.enc = some r.shared) :
    (i,k) ∈ validWraps r.alg r.fp c decap (rs.zipIdx.map (wrappedStanza k c)) := by
  unfold validWraps
  apply List.mem_filterMap.mpr
  refine ⟨(wrappedStanza k c (r,i),i),?_,?_⟩
  · apply List.mk_mem_zipIdx_iff_getElem?.mpr
    simp [hi]
  · let ctx := context c i r.alg r.fp
    have hopen : RFC8439.openAEAD (wrapKey r.shared ctx) z12 (wrapAad ctx)
        (RFC8439.sealAEAD (wrapKey r.shared ctx) z12 (wrapAad ctx) k) = some k := RFC8439.aeadCorrect.open_seal ..
    simp [wrappedStanza,hk,show RFC8439.openAEAD (wrapKey r.shared (context c i r.alg r.fp)) z12
      (wrapAad (context c i r.alg r.fp)) (RFC8439.sealAEAD (wrapKey r.shared (context c i r.alg r.fp))
        z12 (wrapAad (context c i r.alg r.fp)) k) = some k from hopen]

private theorem unique_mem {α : Type} (x : α) (xs : List α) (mem : x ∈ xs)
    (atMost : xs.length ≤ 1) : xs = [x] := by
  cases xs with
  | nil => simp at mem
  | cons a xs => cases xs <;> simp_all

/-- Every addressed key with matching KEM secrets recovers the writer's file key
    when at most one wrap verifies. All header and audience checks follow from the writer. -/
theorem open_made_header (m : Metadata) (k : Bytes) (rs : List Recipient) (h : Header)
    (made : makeHeader m k rs = some h) (i : Nat) (r : Recipient) (hi : rs[i]? = some r)
    (decap : Bytes → Option Bytes) (agreement : decap r.enc = some r.shared)
    (unique : (validWraps r.alg r.fp h.core decap h.stanzas).length ≤ 1) :
    authenticate r.alg r.fp decap h = some k := by
  obtain ⟨hk,_,_,_,_,_,_,nodup,each,rfl⟩ := make_fields m k rs h made
  let body := bodyOf m k rs
  let b := blank m k rs
  have widths (r : Recipient) (hr : r ∈ rs) := (each r hr).1
  have coreEq : body.core = b.core := body_core m k rs hk widths
  change (validWraps r.alg r.fp body.core decap body.stanzas).length ≤ 1 at unique
  have entry : (i,k) ∈ validWraps r.alg r.fp body.core decap body.stanzas := by
    rw [coreEq]; exact wrap_matches k b.core rs r i hi decap agreement
  apply honest_recipient r.alg r.fp k decap _ i (rs.flatMap (·.fp))
  · exact unique_mem _ _ entry unique
  · rfl
  · rfl
  · change RFC8439.openAEAD (audienceKey k body.core) z12 (audienceAad body.core) body.audience = _
    rw [coreEq]
    exact RFC8439.aeadCorrect.open_seal ..
  · change (audienceEntries body.stanzas.length (rs.flatMap (·.fp))).Nodup
    have hn : body.stanzas.length = rs.length := by simp [body,bodyOf]
    rw [hn,fp_entries rs widths]; exact nodup
  · change (audienceEntries body.stanzas.length (rs.flatMap (·.fp)))[i]? = some r.fp
    have hn : body.stanzas.length = rs.length := by simp [body,bodyOf]
    rw [hn,fp_entries rs widths]
    simp [hi]

end QumV3

namespace QumV3

private theorem hashWidth (m : Bytes) : (Fips202.sha3_512 m).length = 64 := by
  rw [Fips202.sha3_512,qum.keccak.spec_sponge_fold]
  simp [show (64+72-1)/72 = 1 by rfl, qum.keccak.squeezeStep,Fips202.rateBytes]

private theorem stanzasBounds (ss : List Stanza)
    (h : ∀ s ∈ ss, kemWidth s.alg = some s.enc.length ∧ s.wrap.length = 48) :
    1172*ss.length ≤ (ss.flatMap Stanza.encode).length ∧
      (ss.flatMap Stanza.encode).length ≤ 1620*ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨hw,hwrap⟩ := h s (by simp)
    have he : 1120 ≤ s.enc.length ∧ s.enc.length ≤ 1568 := by
      cases ha : s.alg <;> simp_all [kemWidth]
    have ht := ih (fun r hr => h r (by simp [hr]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Stanza.encode,descriptor,
      show ∀ n, (u16 n).length = 2 from fun _ => rfl,hwrap]
    omega

private theorem made_header_well_formed (m : Metadata) (k : Bytes) (rs : List Recipient) (h : Header)
    (made : makeHeader m k rs = some h) :
    h.WellFormed ∧ 1490 ≤ h.len ∧ h.len ≤ 54142 := by
  obtain ⟨hk,hi,hs,known,zero,pos,max,_,each,rfl⟩ := make_fields m k rs h made
  let body := bodyOf m k rs
  let b := blank m k rs
  have ns : body.stanzas.length = rs.length := by simp [body,bodyOf]
  have widths (r : Recipient) (hr : r ∈ rs) := (each r hr).1
  have good : ∀ s ∈ body.stanzas, kemWidth s.alg = some s.enc.length ∧ s.wrap.length = 48 := by
    intro s hmem
    change s ∈ rs.zipIdx.map (wrappedStanza k b.core) at hmem
    obtain ⟨⟨r,j⟩,hin,rfl⟩ := List.mem_map.mp hmem
    have hr : r ∈ rs := List.fst_mem_of_mem_zipIdx hin
    refine ⟨(each r hr).2.2,?_⟩
    simp [wrappedStanza,RFC8439.sealAEAD,hk]
  have audience : body.audience.length = 64*body.stanzas.length+16 := by
    rw [ns]
    simp [body,bodyOf,RFC8439.sealAEAD,flat_fp_length rs widths]
  have hw := stanzasBounds body.stanzas good
  have size : 1490 ≤ body.len ∧ body.len ≤ 54142 := by
    unfold Header.len
    rw [audience]
    omega
  refine ⟨⟨hi,hs,hashWidth _,hashWidth _,ns ▸ pos,ns ▸ max,known,zero,good,audience,?_⟩, size⟩
  change body.len ≤ 65536
  omega

/-- The header length range for suite 1 with the currently registered KEMs. -/
theorem made_header_bound (m : Metadata) (k : Bytes) (rs : List Recipient) (h : Header)
    (made : makeHeader m k rs = some h) : 1490 ≤ h.len ∧ h.len ≤ 54142 :=
  (made_header_well_formed m k rs h made).2

/-- The writer always produces a well-formed header and its unique encoding is accepted. -/
theorem parse_made_header (m : Metadata) (k : Bytes) (rs : List Recipient) (h : Header)
    (made : makeHeader m k rs = some h) : parseHeader h.encode = some h :=
  parse_encoded_header h (made_header_well_formed m k rs h made).1

end QumV3
