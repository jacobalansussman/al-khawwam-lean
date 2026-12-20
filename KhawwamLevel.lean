import KhawwamMartinCases
import KhawwamSixth

namespace OldestOpen.Khawwam.Abel
open OldestOpen.Khawwam.Martin

def largeBad (b : ℤ) : Finset ℕ :=
  b.natAbs.primeFactors.filter (fun p => 3 < p)

def dyadicBound (b : ℤ) : ℕ := if b % 64 = 16 then 1 else 2^8

def broadBound (B : ℤ) : ℕ :=
  dyadicBound (core B) * 3^5 * ∏ p ∈ largeBad (core B), p^2

theorem broad_pos (B : ℤ) : 0 < broadBound B := by
  have h2 : 0 < dyadicBound (core B) := by unfold dyadicBound; split <;> decide
  unfold broadBound
  refine Nat.mul_pos (Nat.mul_pos h2 (by decide)) (Finset.prod_pos ?_)
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  exact pow_pos (by omega : 0 < p) _

theorem bad_cap_dvd {B : ℤ} (hn : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (hbad : goodAt (core B) p = false) : p^cap p ∣ broadBound B := by
  by_cases h2 : p = 2
  · subst p
    have h : core B % 64 ≠ 16 := by simpa [goodAt] using hbad
    unfold broadBound
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    simp [dyadicBound,h,cap]
  by_cases h3 : p = 3
  · subst p
    unfold broadBound
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    simp [cap]
  have hb : (p:ℤ) ∣ core B := by
    apply Int.dvd_of_emod_eq_zero
    simpa [goodAt,h2,h3] using hbad
  have hb' : p ∣ (core B).natAbs := Int.natCast_dvd.mp hb
  have hgt : 3 < p := by have := hp.two_le; omega
  have hmem : p ∈ largeBad (core B) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,hb',Int.natAbs_ne_zero.mpr (core_ne hn)⟩,hgt⟩
  rw [show cap p = 2 by simp [cap,h2,h3]]
  unfold broadBound
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q^2) hmem) _

/-- Quantitative level bound, from the necessary support and local caps.
Only a bound is needed, so no assertion of a conductor equality is used. -/
theorem level_divides {B : ℤ} {N : ℕ} (hn : B ≠ 0) (hN : 0<N)
    (support : ∀ p : ℕ, p.Prime → goodAt (core B) p = true → N.factorization p = 0)
    (bounds : ∀ p : ℕ, p.Prime → N.factorization p ≤ cap p) :
    N ∣ broadBound B := by
  have hd := (broad_pos B).ne'
  apply (Nat.factorization_le_iff_dvd hN.ne' hd).mp
  intro p
  by_cases hp : p.Prime
  · cases he : goodAt (core B) p with
    | true => rw [support p hp he]; exact Nat.zero_le _
    | false =>
      exact (bounds p hp).trans
        ((hp.pow_dvd_iff_le_factorization hd).mp (bad_cap_dvd hn hp he))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

#print axioms level_divides
#eval (broadBound 1, broadBound (-432), broadBound (-2))
end OldestOpen.Khawwam.Abel
