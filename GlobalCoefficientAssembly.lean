import LocalCoefficientRecurrence
import Mathlib.Data.Nat.Factorization.Defs
namespace KhawwamGlobalAssembly
open WeierstrassCurve

def localCoefficient (p k : ℕ) : ℤ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    KhawwamLocalCoefficients.primePowerCoefficient p k
  else 0

noncomputable def nativeLocalAtPower (p k : ℕ) : ℤ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (((KhawwamConcreteLocal.E ℚ).baseChange (Padic p)).localEulerFactor (PadicInt p)) (p^k)
  else 0

theorem localCoefficient_correct (p k : ℕ) :
    localCoefficient p k = nativeLocalAtPower p k := by
  unfold localCoefficient nativeLocalAtPower
  split_ifs with hp
  · letI : Fact p.Prime := ⟨hp⟩
    rw [WeierstrassCurve.localEulerFactor,KhawwamGoodFactors.card_residue]
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
    exact (KhawwamLocalCoefficients.primePowerCoefficient_correct p k).symm
  · rfl

def assembledCoefficient (n : ℕ) : ℤ :=
  if n=0 then 0 else
    ∏ p ∈ n.primeFactors, localCoefficient p (n.primeFactorsList.count p)

theorem assembledCoefficient_correct (n : ℕ) :
    assembledCoefficient n =
      if n=0 then 0 else
        ∏ p ∈ n.primeFactors, nativeLocalAtPower p (n.factorization p) := by
  simp only [assembledCoefficient,Nat.primeFactorsList_count_eq,localCoefficient_correct]

#print axioms localCoefficient_correct
#print axioms assembledCoefficient_correct
#eval (List.range 31).map assembledCoefficient
end KhawwamGlobalAssembly
