import QumProofs.SlhdsaTree

open Aeneas Aeneas.Std Result
open qum (abytes bvals bvals_length fill2 setSlice_eq setSlice_append)

namespace qum.slhdsa

theorem fill3 {α : Type} (buf a b c : List α) (h : buf.length = a.length + b.length + c.length) :
    ((buf.setSlice! 0 a).setSlice! a.length b).setSlice! (a.length + b.length) c = a ++ b ++ c := by
  rw [setSlice_eq buf a 0 (by omega)]
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  rw [setSlice_append a _ b (by simp; omega),
    show a.length + b.length = (a ++ b).length by simp,
    setSlice_append (a ++ b) _ c (by simp; omega), List.drop_drop, List.drop_drop,
    List.drop_eq_nil_of_le (by omega), List.append_nil]

/-- Algorithm 18, including the full public and secret key encodings, for all
    six parameter sets and arbitrary seeds and output buffers of the required sizes. -/
theorem slh_keygen_internal_spec (set : ParameterSet) (skSeed skPrf pkSeed pk sk : Slice U8)
    (hSeed : skSeed.length = set.toFips205.params.n)
    (hPrf : skPrf.length = set.toFips205.params.n)
    (hPkSeed : pkSeed.length = set.toFips205.params.n)
    (hPk : pk.length = 2 * set.toFips205.params.n)
    (hSk : sk.length = 4 * set.toFips205.params.n) :
    slh_keygen_internal set skSeed skPrf pkSeed pk sk ⦃ status pk' sk' =>
      status = .Ok () ∧ some (bvals pk', bvals sk') =
        Fips205.keygenInternal set.toFips205 (bvals skSeed) (bvals skPrf) (bvals pkSeed) ⦄ := by
  unfold slh_keygen_internal
  step as ⟨p, hp⟩
  obtain ⟨hn, hd, hh, ha, hk⟩ := hp
  have hpBounds := parameters_bounds set.toFips205
  have hn' : p.n.val ≤ 32 := hn ▸ hpBounds.1.2
  have hSeed' : skSeed.len = p.n := UScalar.eq_of_val_eq (hSeed.trans hn.symm)
  have hPrf' : skPrf.len = p.n := UScalar.eq_of_val_eq (hPrf.trans hn.symm)
  have hPkSeed' : pkSeed.len = p.n := UScalar.eq_of_val_eq (hPkSeed.trans hn.symm)
  simp [hSeed', hPrf', hPkSeed']
  step as ⟨pkLen, hPkLen⟩
  have hPk' : pk.val.length = pkLen.val := by rw [hPkLen, hn]; exact hPk
  simp only [hPk', ite_true]
  step as ⟨skLen, hSkLen⟩
  have hSk' : sk.val.length = skLen.val := by rw [hSkLen, hn]; exact hSk
  simp only [hSk', ite_true]
  have hD : 0 < p.d.val := by rw [hd]; exact hpBounds.2.1.1
  have hH : p.h_prime.val ≤ 9 := by rw [hh]; exact hpBounds.2.2.1
  step as ⟨layer, hLayer⟩
  have hBound : (0#u32).val < 2^(32-p.h_prime.val) := Nat.two_pow_pos _
  step with tree.xmss_node_spec p skSeed pkSeed ⟨layer, 0#u64⟩ 0#u32 p.h_prime hn'
    (hPkSeed.trans hn.symm) (by omega) hBound as ⟨root, hRoot⟩
  step as ⟨pk1, hPk1⟩
  step as ⟨r, hR, hRLen⟩
  step as ⟨pk2, hPk2⟩
  step as ⟨sk1, hSk1⟩
  step as ⟨sk2, hSk2⟩
  step as ⟨sk3, hSk3⟩
  have hr : bvals r = tree.nodeBytes p.n.val root :=
    array_prefix_bytes root r _ (by simpa using hR)
  have hpkEq : bvals pk2 = bvals pkSeed ++ bvals r := by
    rw [copy_result _ _ _ _ hPk2, copy_result _ _ _ _ hPk1,
      show p.n.val = (bvals pkSeed).length by rw [bvals_length, hPkSeed, hn], fill2]
    rw [bvals_length, bvals_length, bvals_length, hPk, hPkSeed, hRLen, hn]
    omega
  have hskEq : bvals sk3 = bvals skSeed ++ bvals skPrf ++ bvals pk2 := by
    rw [copy_result _ _ _ _ hSk3, copy_result _ _ _ _ hSk2, copy_result _ _ _ _ hSk1,
      show p.n.val = (bvals skSeed).length by rw [bvals_length, hSeed, hn],
      show pkLen.val = (bvals skSeed).length + (bvals skPrf).length by
        rw [hPkLen, hn, bvals_length, bvals_length, hSeed, hPrf]; omega,
      fill3]
    rw [bvals_length, bvals_length, bvals_length, hSk, hSeed, hPrf, hpkEq,
      List.length_append, bvals_length, bvals_length, hPkSeed, hRLen, hn]
    omega
  have hFs : (⟨p.n.val, p.d.val, p.h_prime.val, p.a.val, p.k.val⟩ : Fips205.Params) =
      set.toFips205.params := by
    rw [hn, hd, hh, ha, hk]
  rw [hFs] at hRoot
  simp only [hpkEq, hskEq, hr, hn, Fips205.keygenInternal, bvals_length]
  simp [hSeed, hPrf, hPkSeed, List.append_assoc]
  simpa [hn, tree.TreeAddress.spec, hLayer, hd, hh] using hRoot

/-- Wrong seed or output lengths leave both buffers intact. -/
theorem slh_keygen_internal_invalid_length (set : ParameterSet) (skSeed skPrf pkSeed pk sk : Slice U8)
    (h : ¬ (skSeed.length = set.toFips205.params.n ∧ skPrf.length = set.toFips205.params.n ∧
      pkSeed.length = set.toFips205.params.n ∧ pk.length = 2 * set.toFips205.params.n ∧
      sk.length = 4 * set.toFips205.params.n)) :
    slh_keygen_internal set skSeed skPrf pkSeed pk sk ⦃ status outPk outSk =>
      status = .Err .InvalidLength ∧ outPk = pk ∧ outSk = sk ⦄ := by
  unfold slh_keygen_internal
  step as ⟨p, hp⟩
  have hn := hp.1
  have hn' : p.n.val ≤ 32 := hn ▸ (parameters_bounds set.toFips205).1.2
  split
  · simp
  · have hSeed : skSeed.length = set.toFips205.params.n := by scalar_tac
    split
    · simp
    · have hPrf : skPrf.length = set.toFips205.params.n := by scalar_tac
      split
      · simp
      · have hPkSeed : pkSeed.length = set.toFips205.params.n := by scalar_tac
        step as ⟨pkLen, hPkLen⟩
        split
        · simp
        · have hPk : pk.length = 2 * set.toFips205.params.n := by scalar_tac
          step as ⟨skLen, hSkLen⟩
          split
          · simp
          · have hSk : sk.length = 4 * set.toFips205.params.n := by scalar_tac
            exact (h ⟨hSeed, hPrf, hPkSeed, hPk, hSk⟩).elim

end qum.slhdsa
