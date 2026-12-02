import QumProofs.Fips202

namespace HmacSha3

/-- RFC 2104 §2. The key passed here has already been shortened if necessary. -/
def padded (key : List Nat) (pad : Nat) :=
  (key.map (fun b => pad ^^^ b)) ++ List.replicate (72 - key.length) pad

def mac (key msg : List Nat) : List Nat :=
  let k := if key.length > 72 then Fips202.sha3_512 key else key
  Fips202.sha3_512 (padded k 0x5c ++ Fips202.sha3_512 (padded k 0x36 ++ msg))

end HmacSha3
