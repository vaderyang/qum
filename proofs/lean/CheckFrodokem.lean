import QumProofs.FrodoSpec
import QumProofs.VectorIO

open VectorIO

private def part (bytes : ByteArray) (offset length : Nat) : Bytes :=
  (bytes.extract offset (offset + length)).data.toList.map UInt8.toNat

def main : IO Unit := do
  let bytes ← IO.FS.readBinFile "../../tests/data/frodokem/case0.bin"
  let pkStart := 112 + 96
  let skStart := pkStart + FrodoSpec.pkLen
  let ctStart := skStart + FrodoSpec.skLen
  let ssStart := ctStart + FrodoSpec.ctLen
  unless bytes.size == ssStart + 4 * 32 do
    throw (IO.userError "incorrect FrodoKEM fixture size")
  let pk := part bytes pkStart FrodoSpec.pkLen
  let sk := part bytes skStart FrodoSpec.skLen
  let ct := bytes.extract ctStart ssStart
  let ss := part bytes ssStart 32
  let (gotPk, gotSk) := FrodoSpec.keygen (part bytes 0 112)
  checkBytes "FrodoKEM public key" gotPk pk
  checkBytes "FrodoKEM expanded secret key" gotSk sk
  let (gotCt, gotSs) := FrodoSpec.encaps pk (part bytes 112 96)
  checkBytes "FrodoKEM ciphertext" gotCt (part ct 0 FrodoSpec.ctLen)
  checkBytes "FrodoKEM encapsulated secret" gotSs ss
  checkBytes "FrodoKEM decapsulated secret"
    (FrodoSpec.decaps sk (part ct 0 FrodoSpec.ctLen)) ss
  for (offset, i) in [(21503, 1), (21631, 2), (21695, 3)] do
    let edited := ct.set! offset (ct[offset]! ^^^ 1)
    checkBytes s!"FrodoKEM rejection (byte {offset})"
      (FrodoSpec.decaps sk (part edited 0 FrodoSpec.ctLen)) (part bytes (ssStart + 32*i) 32)
  IO.println "FrodoKEM-1344-SHAKE: C reference fixture and all three implicit-rejection cases passed"
