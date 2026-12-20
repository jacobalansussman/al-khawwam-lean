import Mathlib

/-!
Certified geometric truncation bounds and an executable rational cutoff.
This file does not identify an elliptic L-function with a series and does not
assert the coefficient, period, conductor or denominator data for any curve.
-/
namespace OldestOpen.Khawwam.CentralTail

def budget (C q : ℚ) (K : ℕ) : ℚ := C * q ^ K / (1 - q)

theorem exists_budget_lt (C q eps : ℚ) (hC : 0 < C)
    (hq : q < 1) (heps : 0 < eps) :
    ∃ K : ℕ, budget C q K < eps := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos heps (sub_pos.mpr hq)) hC) hq
  refine ⟨K, ?_⟩
  unfold budget
  apply (div_lt_iff₀ (sub_pos.mpr hq)).2
  have h := (lt_div_iff₀ hC).1 hK
  nlinarith

/-- Nat.find searches exact rational inequalities; its termination proof is
provided by the Archimedean geometric decay theorem, not by a cutoff axiom. -/
def cutoff (C q eps : ℚ) (hC : 0 < C) (hq : q < 1) (heps : 0 < eps) : ℕ :=
  Nat.find (exists_budget_lt C q eps hC hq heps)

theorem cutoff_spec (C q eps : ℚ) (hC : 0 < C) (hq : q < 1) (heps : 0 < eps) :
    budget C q (cutoff C q eps hC hq heps) < eps :=
  Nat.find_spec (exists_budget_lt C q eps hC hq heps)

/-- Every complex series with the stated geometric majorant has this explicit
finite-prefix remainder bound. Indices start at zero; range K retains K terms. -/
theorem geometric_tail_error (u : ℕ → ℂ) (C q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : ∀ n, ‖u n‖ ≤ C * q ^ n) (K : ℕ) :
    ‖(∑' n, u n) - ∑ n ∈ Finset.range K, u n‖ ≤ C * q ^ K / (1 - q) := by
  have hs : Summable u :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C).of_norm_bounded hu
  have hsplit := hs.sum_add_tsum_nat_add K
  have htail : (∑' n, u n) - ∑ n ∈ Finset.range K, u n = ∑' n, u (n + K) := by
    rw [← hsplit]
    abel
  rw [htail]
  have hg : HasSum (fun n : ℕ => (C * q ^ K) * q ^ n)
      (C * q ^ K / (1 - q)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ K)
  apply tsum_of_norm_bounded hg
  intro n
  calc
    ‖u (n + K)‖ ≤ C * q ^ (n + K) := hu _
    _ = (C * q ^ K) * q ^ n := by rw [pow_add]; ring

/-- The computed rational cutoff yields a strict analytic error bound,
provided the series majorant has been proved independently. -/
theorem cutoff_error (u : ℕ → ℂ) (C q eps : ℚ)
    (hC : 0 < C) (hq0 : 0 ≤ q) (hq1 : q < 1) (heps : 0 < eps)
    (hu : ∀ n, ‖u n‖ ≤ (C : ℝ) * (q : ℝ) ^ n) :
    ‖(∑' n, u n) -
      ∑ n ∈ Finset.range (cutoff C q eps hC hq1 heps), u n‖ < (eps : ℝ) := by
  apply lt_of_le_of_lt
    (geometric_tail_error u (C : ℝ) (q : ℝ)
      (by exact_mod_cast hq0) (by exact_mod_cast hq1) hu _) 
  have h := cutoff_spec C q eps hC hq1 heps
  unfold budget at h
  exact_mod_cast h

end OldestOpen.Khawwam.CentralTail

#print axioms OldestOpen.Khawwam.CentralTail.exists_budget_lt
#print axioms OldestOpen.Khawwam.CentralTail.cutoff_spec
#print axioms OldestOpen.Khawwam.CentralTail.geometric_tail_error
#print axioms OldestOpen.Khawwam.CentralTail.cutoff_error
#eval OldestOpen.Khawwam.CentralTail.cutoff 2 (1/2) (1/16) (by norm_num) (by norm_num) (by norm_num)
#eval OldestOpen.Khawwam.CentralTail.cutoff 2 (3/4) (1/100) (by norm_num) (by norm_num) (by norm_num)
