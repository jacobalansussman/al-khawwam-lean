import KhawwamEuler

namespace OldestOpen.Khawwam.Abel

theorem sixth_decomp (n : ℕ) (hn : n ≠ 0) : coreNat n * divisor6 n ^ 6 = n := by
  unfold coreNat divisor6
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, ← pow_add, show n.factorization p % 6 +
    n.factorization p / 6 * 6 = n.factorization p by omega]

theorem sixth_decomp_int {B : ℤ} (hn : B ≠ 0) :
    core B * (divisor6 B.natAbs : ℤ)^6 = B := by
  unfold core
  rw [mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, sixth_decomp _ (by omega)]
  exact Int.sign_mul_natAbs B

theorem core_ne {B : ℤ} (hn : B ≠ 0) : core B ≠ 0 := by
  intro hz
  have h := sixth_decomp_int hn
  rw [hz,zero_mul] at h
  exact hn h.symm

theorem divisor_ne {B : ℤ} (hn : B ≠ 0) : (divisor6 B.natAbs : ℤ) ≠ 0 := by
  intro hz
  have h := sixth_decomp_int hn
  simp [hz] at h
  exact hn h.symm

theorem small_exponent (n p : ℕ) : (coreNat n).factorization p < 6 := by
  unfold coreNat
  rw [Nat.factorization_prod_apply (S := n.primeFactors)
    (g := fun q => q ^ (n.factorization q % 6)) (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [Finset.sum_eq_single p]
  · by_cases hp : p.Prime
    · rw [Nat.factorization_pow_self hp]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; decide
  · intro q hq hne
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
    simp [hne, Ne.symm hne]
  · intro hp
    have h0 : n.factorization p = 0 := by
      simpa using (Finsupp.notMem_support_iff.mp
        (show p ∉ n.factorization.support from hp))
    simp [h0]

theorem core_free {B : ℤ} (hn : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (p : ℤ)^6 ∣ core B := by
  have hpos : coreNat B.natAbs ≠ 0 := by
    intro h
    have he := sixth_decomp B.natAbs (by omega)
    rw [h, zero_mul] at he
    omega
  have ha : (core B).natAbs = coreNat B.natAbs := by
    rw [core, Int.natAbs_mul, Int.natAbs_natCast]
    rcases lt_or_gt_of_ne hn with h|h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [Int.sign_eq_one_of_pos h]
  intro hd
  have hd' : p ^ 6 ∣ coreNat B.natAbs := by
    rw [← ha, ← Int.natCast_dvd, Nat.cast_pow]
    exact hd
  exact (not_le.mpr (small_exponent _ _)) ((hp.pow_dvd_iff_le_factorization hpos).mp hd')

#print axioms core_free
end OldestOpen.Khawwam.Abel
