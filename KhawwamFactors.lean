import KhawwamEuler
import ConcreteLocalFactors

/-!
A local obligation stated directly about the native minimal-model polynomials.
Uses Dr. Hoot's checked ConcreteLocalFactors.lean. The integers are executable,
whereas the polynomial and the equalities below live only on the proof side.
-/
namespace OldestOpen.Khawwam.Abel
open Polynomial
scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

noncomputable def expectedPoly (B : ℤ) (p : ℕ) : Polynomial ℤ :=
  1 - C (traceAt (core B) p) * X + C (detAt (core B) p) * X ^ 2

def LocalMatch (B : ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ p : Nat.Primes, (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) =
    expectedPoly B p.val

theorem expected_three (B : ℤ) : expectedPoly B 3 = 1 := by
  simp only [expectedPoly, (local_three _).1, (local_three _).2]
  simp

theorem expected_two_bad (B : ℤ) (hb : core B % 64 ≠ 16) : expectedPoly B 2 = 1 := by
  simp [expectedPoly, (local_two _).1, (local_two _).2, hb]

theorem match_at_two_one :
    ((KhawwamConcreteLocal.E ℚ).baseChange (Padic 2)).localPolynomial (PadicInt 2) =
      expectedPoly 1 2 := by
  rw [KhawwamConcreteLocal.baseChange_E, KhawwamConcreteLocal.local_two,
    expected_two_bad 1 (by norm_num [core,coreNat])]

theorem match_at_three_one :
    ((KhawwamConcreteLocal.E ℚ).baseChange (Padic 3)).localPolynomial (PadicInt 3) =
      expectedPoly 1 3 := by
  rw [KhawwamConcreteLocal.baseChange_E, KhawwamConcreteLocal.local_three, expected_three]

/-- This specializes the remaining local proof to good primes for B=1. -/
theorem match_one_of_large
    (h : ∀ p : Nat.Primes, 3 < p.val →
      ((KhawwamConcreteLocal.E ℚ).baseChange (Padic p.val)).localPolynomial (PadicInt p.val) =
        expectedPoly 1 p.val) : LocalMatch 1 (KhawwamConcreteLocal.E ℚ) := by
  rintro ⟨p, hp⟩
  by_cases h2 : p = 2
  · subst p
    exact match_at_two_one
  by_cases h3 : p = 3
  · subst p
    exact match_at_three_one
  have hmin := hp.two_le
  exact h ⟨p,hp⟩ (show 3 < p by omega)

#print axioms match_one_of_large
end OldestOpen.Khawwam.Abel
