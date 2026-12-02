import QumProofs.PolicySpec
import QumProofs.VectorIO

open QumV3 Spec.Exec
open VectorIO (checkBytes required hex bytesOfSize)

private abbrev Rows := List (List String)

private def named (rows : Rows) (name : String) :=
  rows.filterMap fun row => match row with
    | k::args => if k == name then some args else none
    | [] => none

private def field (rows : Rows) (name : String) : IO Bytes := do
  let [[value]] := named rows name | throw (IO.userError s!"missing {name}")
  hex value

private def signingAlgorithm (id : Nat) : IO KeyAlgorithm :=
  required "registered signing key ID" (KeyAlgorithm.decode (id / 256) (id % 256))

private def recipient : List String → IO (Recipient × (Bytes → Option Bytes))
  | [id,seedS,coinsS,fpS] => do
    let coins ← bytesOfSize coinsS 64
    let fp ← bytesOfSize fpS 64
    if id == "1" then
      let seed ← bytesOfSize seedS 32
      let pk := Spec.publicKey prims xPrims seed
      checkBytes "X-Wing fingerprint" (fingerprint .xwing pk) fp
      let (ss,enc) ← required "X-Wing encapsulation" (Spec.encapsulateDerand prims xPrims pk coins)
      return (⟨.xwing,fp,enc,ss⟩,Spec.decapsulate prims xPrims seed)
    if id == "2" then
      let seed ← bytesOfSize seedS 64
      let (pk,dk) := Spec.keyGenInternalFor .mlkem1024 prims (seed.take 32) (seed.drop 32)
      checkBytes "ML-KEM fingerprint" (fingerprint .mlkem1024 pk) fp
      let (ss,enc) ← required "ML-KEM encapsulation" (Spec.encapsInternalFor .mlkem1024 prims pk (coins.take 32))
      return (⟨.mlkem1024,fp,enc,ss⟩,Spec.decapsInternalFor .mlkem1024 prims dk)
    throw (IO.userError "unknown KEM")
  | _ => throw (IO.userError "invalid recipient manifest")

private def checkRegistry (dir : System.FilePath) (header : Bytes)
    (alg : KeyAlgorithm) (pk : Bytes) : IO Unit := do
  let qpk := publicFile alg pk
  let locked : Locked := ⟨alg, ⟨65536, 3, 4⟩, List.replicate 16 0,
    List.replicate 12 0, List.replicate (alg.seedLen + 16) 0⟩
  let qsk := locked.encode
  unless parsePublic qpk == some (alg, pk) && parseSecret qsk == some locked do
    throw (IO.userError "valid key-container fixtures rejected")
  let rows ← VectorIO.forRows (dir / "registry-rejections.txt") fun row => do
    match row with
    | "#" :: _ => pure ()
    | [kind, offsetText, encoded] =>
      let offset ← required "offset" offsetText.toNat?
      let replacement ← hex encoded
      let edit (base : Bytes) :=
        base.take offset ++ replacement ++ base.drop (offset + replacement.length)
      let rejected ← (match kind with
        | "qum" =>
          let id := replacement.foldl (fun n b => 256*n+b) 0
          let policy : ReadPolicy := ⟨2, [suite, id], [1, 2, id], false, []⟩
          let parseV3 (rest : Bytes) : Option Bool := do
            let h ← parseHeader (magic ++ rest)
            guard (policy.permitsV3 h)
            return true
          pure (dispatch policy (edit header) (fun _ => some true) parseV3).isNone
        | "qpk" => pure (parsePublic (edit qpk)).isNone
        | "qsk" => pure (parseSecret (edit qsk)).isNone
        | _ => throw (IO.userError s!"unknown registry fixture object {kind}") : IO Bool)
      unless rejected do throw (IO.userError s!"accepted {kind} edit at {offset} ({encoded})")
    | _ => throw (IO.userError "invalid registry fixture")
  IO.println s!"closed v3 registry and dispatch fixtures passed ({rows - 2} edits)"

private def check (dir : System.FilePath) (name : String) : IO Unit := do
  let rows := (← IO.FS.lines (dir / (name ++ ".txt"))).toList.map (·.splitOn " ")
  let [[_,lenS,sigS]] := named rows "case" | throw (IO.userError "missing case")
  let len ← required "length" lenS.toNat?
  let sig ← required "signature ID" sigS.toNat?
  let key ← field rows "file_key"
  let id ← field rows "file_id"
  let keys ← (named rows "recipient").mapM recipient
  let rs := keys.map Prod.fst
  let (sender,sk,rnd,pin) ← (do
    if sig == 0 then return (List.replicate 64 0, [], [], none)
    let alg ← signingAlgorithm sig
    let seed ← field rows "sign_seed"
    if 0x103 ≤ sig then
      let spk ← field rows "slh_public"
      let pk ← if sig == 0x106 then do
        let (mpk,_) ← required "FIPS 204 component key" (Fips204.keyGenInternal .mlDsa87 (seed.take 32))
        pure (mpk ++ spk)
      else pure spk
      unless enrolled alg pk do throw (IO.userError "invalid fixture signing key")
      let n := spk.length / 2
      checkBytes "SLH public seed" (spk.take n) (seed.drop (alg.seedLen - n))
      return (fingerprint alg pk,[],[],some (alg,pk))
    let (pk,sk) ← required "signing key generation" (signingKeyGen alg seed)
    return (fingerprint alg pk,sk,← field rows "hedge",some (alg,pk)) :
    IO (Bytes × Bytes × Bytes × Option (KeyAlgorithm × Bytes)))
  let h ← required "header construction" (makeHeader ⟨id,sig,sender⟩ key rs)
  let raw := h.encode
  let wire := (← IO.FS.readBinFile (dir / (name ++ ".qum"))).data.toList.map UInt8.toNat
  checkBytes "entire header" raw (wire.take h.len)
  let parsed ← required "parse header" (parseHeader (wire.take h.len))
  unless parsed == h do throw (IO.userError "parsed header differs")
  checkBytes "commitment" h.commitment (← field rows "commitment")
  let c := h.core
  checkBytes "core" c (← field rows "core")
  let wraps := named rows "wrap"
  unless wraps.length == rs.length do throw (IO.userError "wrap count differs")
  for (((r,s),row),i) in ((rs.zip h.stanzas).zip wraps).zipIdx do
    let [aad,wrap] := row | throw (IO.userError "invalid wrap manifest")
    checkBytes "wrap aad" (wrapAad (context c i r.alg r.fp)) (← hex aad)
    checkBytes "wrap bytes" s.wrap (← hex wrap)
  checkBytes "MAC" h.mac (← field rows "header_mac")
  let hh := headerHash raw
  checkBytes "header hash" hh (← field rows "header_hash")
  -- Exercise both KEM paths on mixed files, including the last position of the largest file.
  for (r,decap) in (keys.take 1 ++ (if keys.length > 1 then keys.getLast?.toList else [])) do
    checkBytes "recipient open" (← required "unique recipient" (authenticate r.alg r.fp decap parsed)) key
  let pt := (List.range len).map (fun i => (131*i+7)%256)
  let records ← required "record encryption" (sealRecords (payloadKey key hh) hh 0 pt)
  let t := transcript records
  checkBytes "transcript" t (← field rows "transcript")
  -- The new profiles are independently signed by the Rust reference producer.
  -- Check the frozen bytes with the FIPS verifiers and the exact-width reader.
  let footer ← if 0x103 ≤ sig then do
    let width ← required "registered trailer width" (sigWidth sig)
    pure ((wire.drop (h.len + records.flatten.length)).take width)
  else required "signing" (signature sig sk rnd hh records)
  if 0x103 ≤ sig then
    checkBytes "signature hash" (Fips202.sha3_512 footer) (← field rows "signature_hash")
  else if sig != 0 then
    checkBytes "signature" footer (← field rows "signature")
  checkBytes "complete envelope" (raw ++ records.flatten ++ footer) wire
  let p ← required "record decryption" (openRecords (payloadKey key hh) hh 0 (wire.drop h.len))
  checkBytes "strict release"
    (← required "sender and EOF" (releaseWithSignatures h hh pin (sig != 0) (some p))) pt
  if 0x103 ≤ sig then
    let (r, decap) ← required "recipient" keys.head?
    let trusted : ReadPolicy := ⟨3,[suite],[1,2],false,pin.toList⟩
    checkBytes "policy and authenticated signed file"
      (← required "trusted sender" (openEnvelopeWithSignatures trusted r.alg r.fp decap wire)) pt
    let mut offsets := [0]
    if sig == 0x106 then offsets := [0, 4627]
    for off in offsets do
      let bad := {p with trailer := p.trailer.set off (p.trailer[off]! ^^^ 1)}
      unless (releaseWithSignatures h hh pin false (some bad)).isNone do
        throw (IO.userError "published with a corrupted signature component")
  if name == "x-empty" then
    let (r,decap) ← required "recipient" keys.head?
    let defaultPolicy : ReadPolicy := ⟨3,[suite],[1,2],false,[]⟩
    let permissive := {defaultPolicy with minimumVersion := 2}
    let pinned := {permissive with senders := [(.mldsa65, List.replicate 1952 0)]}
    let missingPin := {permissive with requireSignature := true}
    let v2 (_ : Bytes) := some true
    let v3 (_ : Bytes) : Option Bool := none
    checkBytes "default unsigned release"
      (← required "default unsigned reader" (openEnvelope defaultPolicy r.alg r.fp decap wire)) pt
    unless dispatch permissive (Spec.magic ++ [0]) v2 v3 == some true do
      throw (IO.userError "rejected explicitly enabled v2")
    for strict in [pinned, missingPin] do
      unless (openEnvelope strict r.alg r.fp decap wire).isNone do
        throw (IO.userError "accepted unsigned v3 under a sender requirement")
      unless (dispatch strict (Spec.magic ++ [0]) v2 v3).isNone do
        throw (IO.userError "accepted v2 under a sender requirement")
  if name == "mixed-short" then
    let (r,decap) ← required "first recipient" keys.head?
    let (alg, pk) ← required "registered sender key" pin
    checkRegistry dir raw alg pk
    let trusted : ReadPolicy := ⟨3,[suite],[1,2],false,pin.toList⟩
    checkBytes "policy and authenticated whole file" (← required "trusted strict reader" (openEnvelope trusted r.alg r.fp decap wire)) pt
    for disabled in [{trusted with kems := [1]}, {trusted with kems := [2]}, {trusted with suites := []},
                     {trusted with minimumVersion := 4}, {trusted with senders := []},
                     {trusted with senders := [], requireSignature := true}] do
      unless (openEnvelope disabled r.alg r.fp decap wire).isNone do throw (IO.userError "ignored file policy")
    let sentinel (_ : Bytes) := some true
    let failing (_ : Bytes) : Option Bool := none
    unless (dispatch {trusted with minimumVersion := 2, senders := []} wire sentinel failing).isNone do
      throw (IO.userError "fell back after v3 rejection")
    unless (dispatch trusted (Spec.magic ++ [0]) sentinel failing).isNone do throw (IO.userError "accepted disabled v2")

    -- Header field truncation, wrap and audience edits precede any record publication.
    for cut in [0,4,6,10,12,14,46,110,174,176,178,1298,1346,1348,1350,2918,2966,h.len-64,h.len-1] do
      unless (parseHeader (raw.take cut)).isNone do throw (IO.userError s!"accepted header truncated at {cut}")
    for off in [1298,2966,h.len-1] do
      let edited := raw.set off (raw[off]! ^^^ 1)
      let changed ← required "edited canonical public framing" (parseHeader edited)
      unless (authenticate r.alg r.fp decap changed).isNone do throw (IO.userError "accepted edited header")
    let (second,decap2) ← required "second recipient" keys[1]?
    let stripped := {h with stanzas := h.stanzas.drop 1, audience := h.audience.drop 64}
    let cut ← required "stripped canonical header" (parseHeader stripped.encode)
    unless (authenticate second.alg second.fp decap2 cut).isNone do throw (IO.userError "opened stripped stanza list")
    let alternate ← required "alternate header" (makeHeader {h.metadata with id := h.metadata.id.set 0 (id[0]! ^^^ 1)} key rs)
    let transplant ← required "alternate stanza" alternate.stanzas.head?
    let splice := {h with stanzas := h.stanzas.set 0 transplant}
    unless (authenticate r.alg r.fp decap splice).isNone do throw (IO.userError "opened spliced stanza")
    let wrongRows := (← IO.FS.lines (dir / "x-empty.txt")).toList.map (·.splitOn " ")
    let (wrong,wrongDecap) ← recipient (← required "other X-Wing key" (named wrongRows "recipient").head?)
    unless (authenticate wrong.alg wrong.fp wrongDecap h).isNone do throw (IO.userError "opened different recipient")
    let downgraded := {h with metadata := {h.metadata with sigId := 0,sender := List.replicate 64 0}}
    unless (authenticate r.alg r.fp decap downgraded).isNone do throw (IO.userError "accepted signature downgrade")
    let wrongPair ← required "different signing key" (Fips204.keyGenInternal .mlDsa87 (List.replicate 32 42))
    unless (release h hh (some (.mldsa87,wrongPair.1)) true (some p)).isNone do throw (IO.userError "accepted other pin")
    let shortSig := {p with trailer := p.trailer.dropLast}
    unless (release h hh pin true (some shortSig)).isNone do throw (IO.userError "accepted truncated signature")
    let newPt := pt.set 0 (pt[0]! ^^^ 1)
    let newRecords ← required "recipient re-encryption" (sealRecords (payloadKey key hh) hh 0 newPt)
    let forged ← required "authorized recipient AEAD" (openRecords (payloadKey key hh) hh 0 (newRecords.flatten ++ footer))
    unless (release h hh pin true (some forged)).isNone do throw (IO.userError "accepted changed payload under sender signature")
    let extra := {p with trailer := p.trailer ++ [0]}
    unless (release h hh pin true (some extra)).isNone do throw (IO.userError "published appended data")
    unless (release h hh none true (some p)).isNone do throw (IO.userError "published without sender pin")
    let bad := {p with trailer := p.trailer.set 0 (p.trailer[0]! ^^^ 1)}
    unless (release h hh pin true (some bad)).isNone do throw (IO.userError "published wrong signature")
    let start := wire.drop h.len
    for cut in [0,3,4,4+len,4+len+15] do
      unless (openRecords (payloadKey key hh) hh 0 (start.take cut)).isNone do throw (IO.userError "accepted short record")
  if name == "x-over" then
    unless (openRecords (payloadKey key hh) hh 0 (records.reverse.flatten ++ footer)).isNone do
      throw (IO.userError "accepted reordered records")
    unless (openRecords (payloadKey key hh) hh 0 (u32 65537 ++ (wire.drop (h.len+4)))).isNone do
      throw (IO.userError "accepted oversized record length")
  IO.println s!"v3 fixture {name} passed"

private def checkSigningKeys (dir : System.FilePath) : IO Unit := do
  let rows := (← IO.FS.lines (dir / "signing-keys.txt")).toList.map (·.splitOn " ")
  -- The manifest supplies the independently derived Argon2id output.
  -- The RFC 9106 runner checks the KDF separately.
  let key ← field rows "unlock_key"
  let cases := named rows "key"
  unless cases.length == 4 do throw (IO.userError "expected four signing key vectors")
  let salt := List.replicate 16 3
  let nonce := List.replicate 12 4
  let password := "QUM v3 fixture password".toList.map Char.toNat
  for (row,id) in cases.zip [0x103,0x104,0x105,0x106] do
    let [idText,seedText,fpText,qpkText,qskText] := row
      | throw (IO.userError "invalid signing key vector")
    unless idText.toNat? == some id do throw (IO.userError "wrong signing key vector ID")
    let alg ← signingAlgorithm id
    let seed ← bytesOfSize seedText alg.seedLen
    let qpk ← hex qpkText
    let qsk ← hex qskText
    let (parsedAlg, pk) ← required "parse signing QPK" (parsePublic qpk)
    unless parsedAlg == alg do throw (IO.userError "wrong QPK algorithm")
    checkBytes "QPK" (publicFile alg pk) qpk
    let mlWidth := if id == 0x106 then 2592 else 0
    let n := (pk.length - mlWidth) / 2
    checkBytes "SLH public seed" ((pk.drop mlWidth).take n) (seed.drop (alg.seedLen - n))
    if id == 0x106 then
      let (mpk,_) ← required "FIPS 204 component key" (Fips204.keyGenInternal .mlDsa87 (seed.take 32))
      checkBytes "ML-DSA component key" (pk.take mlWidth) mpk
    checkBytes "QPK fingerprint" (fingerprint alg pk) (← bytesOfSize fpText 64)
    let k : Locked := ⟨alg, ⟨65536,3,4⟩, salt, nonce, []⟩
    let wrapped := RFC8439.sealAEAD key nonce (domain "QUM secret key v1" ++ k.header) seed
    let locked := {k with wrapped := wrapped}
    checkBytes "QSK" locked.encode qsk
    unless parseSecret qsk == some locked do throw (IO.userError "invalid QSK")
    checkBytes "authenticated QSK seed"
      (← required "QSK authentication" (unlock (fun _ _ _ => key) RFC8439.openAEAD qsk password))
      seed
  IO.println "v3 signing QPK and QSK fixtures passed (4 pairs)"

private def duplicate (dir : System.FilePath) : IO Unit := do
  let rows := (← IO.FS.lines (dir / "duplicate-audience.txt")).toList.map (·.splitOn " ")
  let keys ← (named rows "recipient").mapM recipient
  let wire := (← IO.FS.readBinFile (dir / "duplicate-audience.qum")).data.toList.map UInt8.toNat
  let size := ((wire.drop 6).take 4).foldl (fun a b => 256*a+b) 0
  let h ← required "duplicate header framing" (parseHeader (wire.take size))
  let key ← field rows "file_key"
  checkBytes "duplicate fixture authenticated MAC" h.mac (headerMac key h.body)
  unless (makeHeader h.metadata key (keys.map Prod.fst)).isNone do throw (IO.userError "writer accepted duplicate")
  for (r,decap) in keys do
    unless (authenticate r.alg r.fp decap h).isNone do throw (IO.userError "reader accepted duplicate audience")
  IO.println "v3 authenticated duplicate fixture rejected"

def main (args : List String) : IO Unit := do
  let dir := System.FilePath.mk (args.head?.getD "../../tests/data/v3")
  for name in ["x-empty","k-one","mixed-short","mixed-full","x-over","maximum-audience",
      "x-slh128s","k-composite"] do
    check dir name
  duplicate dir
  checkSigningKeys dir
