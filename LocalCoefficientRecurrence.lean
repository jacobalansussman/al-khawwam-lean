import GoodPrimeFactors
open WeierstrassCurve
namespace KhawwamLocalCoefficients
def recurrence (a q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | n+2 => a * recurrence a q (n+1) - q * recurrence a q n

noncomputable def series (a q : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (recurrence a q)

theorem quadratic_inverse (a q : ℤ) :
    (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X^2) *
      series a q = 1 := by
  have he : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X^2) *
      series a q = series a q -
        PowerSeries.C a * (PowerSeries.X^1 * series a q) +
        PowerSeries.C q * (PowerSeries.X^2 * series a q) := by ring
  rw [he]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',
    series,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  rcases n with _ | (_ | n)
  · simp [recurrence]
  · simp [recurrence]
  · simp [recurrence]

theorem inverse_coeff (a q : ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit
      (1-PowerSeries.C a*PowerSeries.X+PowerSeries.C q*PowerSeries.X^2) 1) =
        recurrence a q n := by
  let f : PowerSeries ℤ := 1-PowerSeries.C a*PowerSeries.X+PowerSeries.C q*PowerSeries.X^2
  have hc : PowerSeries.constantCoeff f = (1:ℤ) := by simp [f]
  have hi := PowerSeries.invOfUnit_mul f 1 hc
  have hs : PowerSeries.invOfUnit f 1 = series a q := by
    calc
      PowerSeries.invOfUnit f 1 = PowerSeries.invOfUnit f 1 * (f * series a q) := by
        rw [quadratic_inverse]; simp
      _ = series a q := by rw [← mul_assoc,hi,one_mul]
  rw [hs]
  exact PowerSeries.coeff_mk _ _

variable (p : ℕ) [Fact p.Prime]
def primePowerCoefficient (n : ℕ) : ℤ :=
  if p=2 ∨ p=3 then if n=0 then 1 else 0
  else recurrence ((p:ℤ)+1-(KhawwamGoodFactors.countOne p:ℤ)) p n

theorem primePowerCoefficient_correct (n : ℕ) :
    PowerSeries.coeff n (((KhawwamConcreteLocal.E ℚ).baseChange (Padic p)).localPowerSeries
      (PadicInt p)) = primePowerCoefficient p n := by
  unfold WeierstrassCurve.localPowerSeries primePowerCoefficient
  by_cases hb : p=2 ∨ p=3
  · rw [if_pos hb]
    have hp : ((KhawwamConcreteLocal.E ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) = 1 := by
      rw [KhawwamConcreteLocal.baseChange_E]
      rcases hb with rfl | rfl
      · exact KhawwamConcreteLocal.local_two
      · exact KhawwamConcreteLocal.local_three
    rw [hp]
    have hi : PowerSeries.invOfUnit (1:PowerSeries ℤ) 1 = 1 := by
      simpa using PowerSeries.invOfUnit_mul (1:PowerSeries ℤ) 1 (by simp)
    simpa [hi] using (PowerSeries.coeff_one (R:=ℤ) n)
  · rw [if_neg hb,KhawwamGoodFactors.concrete_good p (fun h => hb (Or.inl h))
      (fun h => hb (Or.inr h))]
    simpa only [Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_one,
      Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow]
      using inverse_coeff ((p:ℤ)+1-(KhawwamGoodFactors.countOne p:ℤ)) p n

#print axioms primePowerCoefficient_correct
#eval letI : Fact (Nat.Prime 2) := ⟨by decide⟩; (List.range 6).map (primePowerCoefficient 2)
#eval letI : Fact (Nat.Prime 5) := ⟨by decide⟩; (List.range 6).map (primePowerCoefficient 5)
#eval letI : Fact (Nat.Prime 7) := ⟨by decide⟩; (List.range 6).map (primePowerCoefficient 7)
end KhawwamLocalCoefficients
