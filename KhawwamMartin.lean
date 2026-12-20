import Mathlib

/-!
Kimball Martin, arXiv:2302.13127v4, Proposition 2.1 => Corollary 2.2 for d=1.
This part has no dependency on any OAI or elliptic-curve declarations.
Martin's trace conclusion is an explicit argument, never an axiom.
-/
namespace OldestOpen.Khawwam.Martin
open Polynomial

def cap (p : ℕ) : ℕ := if p = 2 then 8 else if p = 3 then 5 else 2

/-- ceil((e - v_p(3))/2) - 1 - v_p(2), in the range of Proposition 2.1. -/
def depth (p e : ℕ) : ℕ :=
  (e + 1 - (if p = 3 then 1 else 0)) / 2 - 1 - (if p = 2 then 1 else 0)

def threshold (p : ℕ) : ℕ := if p = 2 then 9 else 3

def TraceAt (m : ℕ) : Prop :=
  ∃ z : ℂ, IsPrimitiveRoot z m ∧ ∃ t : ℚ, z + z⁻¹ = (t : ℂ)

/-- The trace generates a quadratic equation over the rationals. -/
theorem trace_totient {m : ℕ} (hm : 0 < m) (ht : TraceAt m) :
    Nat.totient m ≤ 2 := by
  obtain ⟨z,hz,t,e⟩ := ht
  have hn : z ≠ 0 := by
    intro h
    simpa [h,hm.ne'] using hz.pow_eq_one
  let P : ℚ[X] := X^2 - C t * X + 1
  have hdeg : P.natDegree = 2 := by
    unfold P
    compute_degree!
  have hmon : P.Monic := by
    change P.coeff P.natDegree = 1
    rw [hdeg]
    simp [P,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_add,coeff_one]
  have hroot : aeval z P = 0 := by
    simp only [P,map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C]
    change z^2 - (t:ℂ)*z + 1 = 0
    rw [← e,add_mul,inv_mul_cancel₀ hn]
    ring
  have h := natDegree_le_natDegree (minpoly.min ℚ z hmon hroot)
  rwa [← cyclotomic_eq_minpoly_rat hz hm, natDegree_cyclotomic, hdeg] at h

theorem cap_lt_threshold_le (p e : ℕ) (h : cap p < e) : threshold p ≤ e := by
  simp only [cap,threshold] at *
  split_ifs at * <;> omega

theorem too_many {p e : ℕ} (hp : p.Prime) (h : cap p < e) :
    2 < Nat.totient (p ^ depth p e) := by
  have hr : 0 < depth p e := by
    simp only [depth,cap] at *
    split_ifs at * <;> omega
  rw [Nat.totient_prime_pow hp hr]
  by_cases h2 : p = 2
  · subst p
    have h4 : 2 ≤ depth 2 e - 1 := by
      norm_num [cap] at h
      norm_num [depth] <;> omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h4
    simpa only [show (2:ℕ)-1=1 by decide, mul_one] using
      (show 2 < 2^(depth 2 e - 1) from lt_of_lt_of_le (by decide : 2 < 2^2) hpow)
  by_cases h3 : p = 3
  · subst p
    have h3' : 1 ≤ depth 3 e - 1 := by
      norm_num [cap] at h
      norm_num [depth] <;> omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) h3'
    omega
  have h5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    have := hp.two_le
    omega
  have h1 : 1 ≤ p^(depth p e - 1) := Nat.succ_le_of_lt (pow_pos hp.pos _)
  exact lt_of_lt_of_le (by omega : 2 < p-1) (Nat.le_mul_of_pos_left _ h1)

/-- The specialized arithmetic conclusion of Corollary 2.2. -/
theorem corollary22 {p e : ℕ} (hp : p.Prime)
    (h21 : threshold p ≤ e → TraceAt (p^depth p e)) : e ≤ cap p := by
  by_contra! h
  have htr := h21 (cap_lt_threshold_le p e h)
  exact (not_le.mpr (too_many hp h))
    (trace_totient (pow_pos hp.pos _) htr)

/-- Degree-divisibility version, for a provider with only the final clause
of Proposition 2.1. This uses φ(p^r) ∣ 2d with d=1. -/
theorem corollary22_dvd {p e : ℕ} (hp : p.Prime)
    (h21 : threshold p ≤ e → Nat.totient (p^depth p e) ∣ 2) : e ≤ cap p := by
  by_contra! h
  exact (not_le.mpr (too_many hp h)) (Nat.le_of_dvd (by decide)
    (h21 (cap_lt_threshold_le p e h)))

#print axioms trace_totient
#print axioms corollary22
#print axioms corollary22_dvd
end OldestOpen.Khawwam.Martin
