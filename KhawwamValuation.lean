import KhawwamGood

namespace OldestOpen.Khawwam.Abel
open WeierstrassCurve

theorem disc_exponent (b : ℤ) (p : ℕ) [Fact p.Prime] (hb : b ≠ 0) :
    padicValInt p (signedDisc b) = padicValInt p (-432) + 2 * padicValInt p b := by
  rw [signedDisc, padicValInt.mul (by norm_num) (pow_ne_zero _ hb),
    pow_two, padicValInt.mul hb hb, two_mul]

theorem three_any (B : ℤ) (hn : B ≠ 0) :
    ((mordell B ℚ).baseChange (Padic 3)).localPolynomial (PadicInt 3) =
      expectedPoly B 3 := by
  rw [expected_three]
  apply mordell_local_bad _ _ hn
  have h : padicValInt 3 (-432) = 3 := by
    have h1 := (padicValInt_dvd_iff (p:=3) 3 (-432)).mp (by decide)
    have h2 := mt (padicValInt_dvd_iff (p:=3) 4 (-432)).mpr
      (by decide : ¬ (3:ℤ)^4 ∣ -432)
    omega
  rw [disc_exponent B 3 hn,h]
  omega

theorem odd_bad (B : ℤ) (p : ℕ) [Fact p.Prime] (hn : B ≠ 0)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (hb : (p:ℤ) ∣ core B) :
    ((mordell B ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) =
      expectedPoly B p := by
  have hp := (Fact.out : p.Prime)
  have h : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2' : ¬ (p:ℤ) ∣ 2 := by
    exact_mod_cast (show ¬ p ∣ 2 from fun d => h2 ((Nat.prime_dvd_prime_iff_eq hp
      (by decide : Nat.Prime 2)).mp d))
  have h3' : ¬ (p:ℤ) ∣ 3 := by
    exact_mod_cast (show ¬ p ∣ 3 from fun d => h3 ((Nat.prime_dvd_prime_iff_eq hp
      (by decide : Nat.Prime 3)).mp d))
  have h432 : ¬ (p:ℤ) ∣ -432 := by
    rw [show (-432:ℤ) = -(2^4 * 3^3) by norm_num, dvd_neg]
    intro he
    rcases h.dvd_or_dvd he with e|e
    · exact h2' (h.dvd_of_dvd_pow e)
    · exact h3' (h.dvd_of_dvd_pow e)
  have he : padicValInt p (-432) = 0 := by
    have hu := mt (padicValInt_dvd_iff (p:=p) 1 (-432)).mpr (by simpa using h432)
    omega
  have hl := (padicValInt_dvd_iff (p:=p) 1 (core B)).mp (by simpa using hb)
  have hu := mt (padicValInt_dvd_iff (p:=p) 6 (core B)).mpr (core_free hn hp)
  have hn' := core_ne hn
  have hv : ¬ (12:ℤ) ∣ (padicValInt p (signedDisc (core B)) : ℤ) := by
    rw [disc_exponent _ _ hn', he]
    omega
  rw [core_transport B p hn, mordell_local_bad _ p hn' hv]
  simp [expectedPoly, traceAt, detAt, goodAt, h2, Int.emod_eq_zero_of_dvd hb]

theorem odd_any (B : ℤ) (p : ℕ) [Fact p.Prime] (hn : B ≠ 0) (h2 : p ≠ 2) :
    ((mordell B ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) =
      expectedPoly B p := by
  by_cases h3 : p = 3
  · subst p
    exact three_any B hn
  by_cases hb : (p:ℤ) ∣ core B
  · exact odd_bad B p hn h2 h3 hb
  exact odd_good B p hn h2 h3 hb

theorem two_exponent (b : ℤ) (hb : b ≠ 0)
    (hg : ((mordell b (Padic 2)).minimal (PadicInt 2)).HasGoodReduction (PadicInt 2))
    (hf : ¬ (2:ℤ)^6 ∣ b) : padicValInt 2 b = 4 := by
  have he := mordell_good_requires b 2 hb hg
  have h : padicValInt 2 (-432) = 4 := by
    have h1 := (padicValInt_dvd_iff (p:=2) 4 (-432)).mp (by decide)
    have h2 := mt (padicValInt_dvd_iff (p:=2) 5 (-432)).mpr
      (by decide : ¬ (2:ℤ)^5 ∣ -432)
    omega
  have hu := mt (padicValInt_dvd_iff (p:=2) 6 b).mpr hf
  rw [disc_exponent b 2 hb,h] at he
  omega

#print axioms odd_any
end OldestOpen.Khawwam.Abel
