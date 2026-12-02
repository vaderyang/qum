import QumProofs.SlhdsaChain
import QumProofs.SlhdsaDigits

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length abytes_length abytes_setSlice setSlice_eq)

namespace qum.slhdsa.tree

theorem digit_at {size : Usize} (digits : Array U32 size) (spec : List Nat) (i len : Nat)
    (hi : i < len) (hl : len ≤ size.val) (hs : (advals digits).take len = spec) :
    (digits.val[i]'(by simp; omega)).val = spec[i]! := by
  have ha : i < (advals digits).length := by rw [advals_length]; omega
  have ht : i < ((advals digits).take len).length := by rw [List.length_take, advals_length]; omega
  rw [← hs, getElem!_pos ((advals digits).take len) i ht, List.getElem_take,
    ← getElem!_pos (advals digits) i ha,
    advals_get digits i (by simp; omega)]

private def signatureChunk (skSeed pkSeed : Fips205.Bytes) (base : Fips205.TreeAddress)
    (keyPair : Nat) (digits : List Nat) (i : Nat) : Fips205.Bytes :=
  Fips205.chain pkSeed base keyPair i 0 (Fips205.wotsSk skSeed pkSeed base keyPair i) digits[i]!

private theorem wots_sign_loop_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (signature : Slice U8) (digits : Array U32 67#usize) (i : Usize)
    (spec : List Nat) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val)
    (hlen : signature.length = (2*p.n.val + 3) * p.n.val)
    (hi : i.val ≤ 2*p.n.val + 3) (hd : (advals digits).take (2*p.n.val + 3) = spec)
    (hDigits : ∀ j < 2*p.n.val + 3, spec[j]! ≤ 15)
    (hp : (bvals signature).take (i.val*p.n.val) =
      (List.range i.val).flatMap (signatureChunk (bvals skSeed) (bvals pkSeed) base.spec keyPair.val spec)) :
    wots_sign_loop p.n p.d p.h_prime p.a p.k skSeed pkSeed base keyPair signature p.n digits i
      ⦃ out => out.length = signature.length ∧ bvals out = (List.range (2*p.n.val+3)).flatMap
        (signatureChunk (bvals skSeed) (bvals pkSeed) base.spec keyPair.val spec) ⦄ := by
  unfold wots_sign_loop
  step as ⟨len, hLen⟩
  have hLen' : len.val ≤ 67 := by omega
  split
  · have hi' : i.val < len.val := by scalar_tac
    have hfit := Nat.mul_le_mul_right p.n.val (show i.val+1 ≤ len.val by omega)
    rw [Nat.add_mul, Nat.one_mul, hLen, ← hlen] at hfit
    have hMax : len.val * p.n.val ≤ 2144 := Nat.mul_le_mul hLen' hn
    have hPk : pkSeed.length ≤ 32 := hk ▸ hn
    step as ⟨c, hC⟩
    step as ⟨x, hX⟩
    step as ⟨ci, hCI⟩
    step as ⟨endIdx, hEndIdx⟩
    have hEnd : endIdx.val = spec[i.val]! := by
      rw [hEndIdx]
      exact digit_at digits spec i.val _ (by omega) (by change 2*p.n.val+3 ≤ 67; omega) hd
    have hE : endIdx.val ≤ 15 := by rw [hEnd]; apply hDigits; omega
    step as ⟨s, back, hS, hSL, hBack⟩
    step as ⟨v, hVL, hV⟩
    step as ⟨off, hOff⟩
    step as ⟨src, hSrc, hSrcLen⟩
    step as ⟨sig', hSig'⟩
    step
    step
    step as ⟨j, hj⟩
    have hsrcBytes : bvals src = bvals v := by
      have hlen' : (bvals v).length = p.n.val := by rw [bvals_length, hVL, hSL]
      rw [array_prefix_bytes (back v) src _ (by simpa using hSrc),
        abytes_setSlice x _ 0 v (hBack v), ← hlen', ← Nat.zero_add (bvals v).length,
        take_after_copy _ _ _ (by rw [abytes_length, hlen', Nat.zero_add]; exact hn)]
      simp
    have hInput : bvals s = nodeBytes pkSeed.length x := by
      rw [array_prefix_bytes x s _ (by simpa using hS)]
      simp [nodeBytes, hk]
    have hc : c.val = i.val := by rw [hC, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hv : bvals src =
        signatureChunk (bvals skSeed) (bvals pkSeed) base.spec keyPair.val spec i.val := by
      rw [hsrcBytes, hV, hInput, hX, hCI.trans hC.symm, hc, hEnd]
      rfl
    have hLen' : sig'.length = signature.length := by simp [Slice.length, hSig']
    have hPart : (bvals src).length = p.n.val := by rw [bvals_length, hSrcLen]
    have hPos : j.val*p.n.val = off.val + (bvals src).length := by
      rw [hPart, hj, hOff, Nat.add_mul, Nat.one_mul]
    have hPrefix : (bvals sig').take (j.val*p.n.val) = (List.range j.val).flatMap
        (signatureChunk (bvals skSeed) (bvals pkSeed) base.spec keyPair.val spec) := by
      rw [copy_result _ _ _ _ hSig', hPos, take_after_copy _ _ _ (by rwa [hPart,bvals_length,hOff]),
        hOff, hp, hj, List.range_succ, List.flatMap_append]
      simp [hv]
    have hdec : 2*p.n.val+3-j.val < 2*p.n.val+3-i.val := by omega
    step with wots_sign_loop_spec p skSeed pkSeed base keyPair sig' digits j spec hn hk
      (hLen'.trans hlen) (by omega) hd hDigits hPrefix as ⟨out, ho, hout⟩
    exact ⟨ho.trans hLen', hout⟩
  · have he : i.val = 2*p.n.val + 3 := by scalar_tac
    have hl : (bvals signature).length = i.val*p.n.val := by rw [bvals_length, he, hlen]
    rw [List.take_of_length_le (le_of_eq hl)] at hp
    simpa only [WP.spec_ok, true_and, he] using hp
termination_by 2*p.n.val+3-i.val
decreasing_by assumption

/-- Algorithm 7 on n-byte messages and a buffer of exactly one WOTS+ signature. -/
@[step] theorem wots_sign_spec (p : Params) (skSeed pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (msg signature : Slice U8) (hn : p.n.val ≤ 32)
    (hk : pkSeed.length = p.n.val) (hm : msg.length = p.n.val)
    (hl : signature.length = (2*p.n.val + 3)*p.n.val) :
    wots_sign p skSeed pkSeed base keyPair msg signature ⦃ out =>
      out.length = signature.length ∧ bvals out = Fips205.wotsSign
        ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩ (bvals skSeed) (bvals pkSeed)
        base.spec keyPair.val (bvals msg) ⦄ := by
  unfold wots_sign
  step as ⟨digits, hDigits⟩
  step with wots_sign_loop_spec p skSeed pkSeed base keyPair signature digits 0#usize _ hn hk hl
    (by simp) hDigits (fun j hj => Nat.le_of_lt_succ (Fips205.wotsDigits_lt _ _ j hj))
    (by simp) as ⟨out, ho, hs⟩
  exact ⟨ho, hs⟩

private def signatureEndpoint (pkSeed signature : Fips205.Bytes) (base : Fips205.TreeAddress)
    (keyPair n : Nat) (digits : List Nat) (i : Nat) : Fips205.Bytes :=
  Fips205.chain pkSeed base keyPair i digits[i]! (Fips205.chunk signature (i*n) n) (15-digits[i]!)

private theorem wots_pk_from_sig_loop_spec (pkSeed : Slice U8) (base : TreeAddress) (keyPair : U32)
    (signature : Slice U8) (n len : Usize) (digits : Array U32 67#usize) (endpoints : Array U8 2144#usize)
    (i : Usize) (spec : List Nat) (hn : n.val ≤ 32) (hk : pkSeed.length = n.val)
    (hlen : len.val ≤ 67) (hSig : signature.length = len.val*n.val) (hi : i.val ≤ len.val)
    (hd : (advals digits).take len.val = spec) (hDigits : ∀ j < len.val, spec[j]! ≤ 15)
    (hp : (abytes endpoints).take (i.val*n.val) = (List.range i.val).flatMap
      (signatureEndpoint (bvals pkSeed) (bvals signature) base.spec keyPair.val n.val spec)) :
    wots_pk_from_sig_loop pkSeed base keyPair signature n len digits endpoints i ⦃ out =>
      (abytes out).take (len.val*n.val) = (List.range len.val).flatMap
        (signatureEndpoint (bvals pkSeed) (bvals signature) base.spec keyPair.val n.val spec) ⦄ := by
  unfold wots_pk_from_sig_loop
  split
  · have hi' : i.val < len.val := by scalar_tac
    have hfit := Nat.mul_le_mul_right n.val (show i.val+1 ≤ len.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hfit
    have hmax : len.val*n.val ≤ 2144 := Nat.mul_le_mul hlen hn
    have hn' : pkSeed.length ≤ 32 := hk ▸ hn
    step as ⟨pos, hPos⟩
    step as ⟨stop, hStop⟩
    step as ⟨v, put, _, hv, hPut⟩
    step as ⟨src, hSrc, hSrcLen⟩
    step as ⟨copied, hCopied⟩
    step as ⟨index, hIndex⟩
    step as ⟨start, hStart⟩
    have hStart' : start.val = spec[i.val]! := by
      rw [hStart]; exact digit_at digits spec _ _ hi' (by exact hlen) hd
    have hD : start.val ≤ 15 := hStart' ▸ hDigits _ hi'
    have hN : copied.length = n.val := by
      change copied.val.length = n.val
      rw [hCopied, List.length_setSlice!]
      change v.length = n.val
      rw [hv, hStop]; omega
    step as ⟨value, hValueLen, hValue⟩
    step as ⟨j, hj⟩
    have hSrc' : bvals src = Fips205.chunk (bvals signature) (i.val*n.val) n.val := by
      rw [slice_bytes signature src _ _ hSrc, hStop, hPos]; simp
    have hV : bvals copied = bvals src := by
      have hS : (bvals src).length = n.val := by rw [bvals_length, hSrcLen, hStop]; omega
      rw [copy_result _ _ _ _ hCopied, setSlice_eq _ _ _ (by rw [hS,bvals_length,hv,hStop]; omega)]
      have hdrop : List.drop (bvals src).length (bvals v) = [] := by
        apply List.drop_eq_nil_of_le; rw [bvals_length, hv, hStop, hS]; omega
      simp [hdrop]
    have hI : index.val = i.val := by
      rw [hIndex, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hE : bvals value =
        signatureEndpoint (bvals pkSeed) (bvals signature) base.spec keyPair.val n.val spec i.val := by
      rw [hValue, hI, hStart', hV, hSrc']
      rfl
    have hL : (bvals value).length = n.val := by rw [bvals_length, hValueLen, hN]
    have hp' : (abytes (put value)).take (j.val*n.val) = (List.range j.val).flatMap
        (signatureEndpoint (bvals pkSeed) (bvals signature) base.spec keyPair.val n.val spec) := by
      have he : j.val*n.val = pos.val+(bvals value).length := by
        rw [hj, Nat.add_mul, Nat.one_mul, hPos, hL]
      rw [abytes_setSlice _ _ _ _ (hPut value), he,
        take_after_copy _ _ _ (by
          rw [abytes_length, hL, hPos]; change i.val*n.val+n.val ≤ 2144; omega), hPos, hp, hj,
        List.range_succ, List.flatMap_append]
      simp [hE]
    have hdec : len.val-j.val < len.val-i.val := by omega
    exact wots_pk_from_sig_loop_spec pkSeed base keyPair signature n len digits (put value)
      j spec hn hk hlen hSig (by omega) hd hDigits hp'
  · have he : i.val = len.val := by scalar_tac
    simpa only [WP.spec_ok, he] using hp
termination_by len.val-i.val
decreasing_by assumption

/-- Algorithm 8, including the chain suffixes and public-key compression. -/
@[step] theorem wots_pk_from_sig_spec (p : Params) (pkSeed : Slice U8) (base : TreeAddress)
    (keyPair : U32) (msg signature : Slice U8) (hn : p.n.val ≤ 32) (hk : pkSeed.length = p.n.val)
    (hm : msg.length = p.n.val) (hSig : signature.length = (2*p.n.val+3)*p.n.val) :
    wots_pk_from_sig p pkSeed base keyPair msg signature ⦃ out =>
      nodeBytes p.n.val out = Fips205.wotsPkFromSig
        ⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩ (bvals pkSeed)
        base.spec keyPair.val (bvals msg) (bvals signature) ⦄ := by
  unfold wots_pk_from_sig
  step as ⟨len, hLen⟩
  step as ⟨digits, hDigits⟩
  have hL : len.val ≤ 67 := by omega
  have hfit : len.val*p.n.val ≤ 2144 := Nat.mul_le_mul hL hn
  have hn' : pkSeed.length ≤ 32 := hk ▸ hn
  step with wots_pk_from_sig_loop_spec pkSeed base keyPair signature p.n len digits _ 0#usize _ hn hk
    hL (by rwa [hLen]) (by simp) (by rwa [hLen]) (fun j hj =>
      Nat.le_of_lt_succ (Fips205.wotsDigits_lt _ _ j (by simpa [Fips205.Params.len, ← hLen] using hj)))
      (by simp) as ⟨ends, hEnds⟩
  step as ⟨adrs, hAdrs⟩
  step as ⟨lenBytes, hLenBytes⟩
  step as ⟨s, hS, _⟩
  step as ⟨out, hOut⟩
  rw [← hk, hOut, hAdrs, array_prefix_bytes ends s _ (by simpa using hS), hLenBytes, hEnds]
  simp only [Fips205.wotsPkFromSig, Fips205.Params.len, hLen, hk, WOTS_PK]
  rfl

end qum.slhdsa.tree
