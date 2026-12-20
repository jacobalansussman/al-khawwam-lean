import OAI.NumberTheory.EllipticRank.Statement
import Mathlib.Tactic
open WeierstrassCurve
namespace KhawwamConcreteLocal
def E (K : Type*) [Field K] : WeierstrassCurve K := ⟨0,0,0,0,1⟩

theorem c4_zero (K : Type*) [Field K] : (E K).c₄ = 0 := by
  simp [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
theorem disc (K : Type*) [Field K] : (E K).Δ = -432 := by
  norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

variable (p : ℕ) [Fact p.Prime]

theorem minimal_c4 : ((E (Padic p)).minimal (PadicInt p)).c₄ = 0 := by
  simp [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_c₄, c4_zero]

theorem not_mult :
    ¬ ((E (Padic p)).minimal (PadicInt p)).HasMultiplicativeReduction (PadicInt p) := by
  intro h
  have hh := h.multiplicativeReduction
  rw [minimal_c4] at hh
  simpa using hh

theorem good_val_zero (W : WeierstrassCurve (Padic p))
    (h : W.HasGoodReduction (PadicInt p)) : W.Δ.valuation = 0 := by
  letI := h
  have hv := h.goodReduction
  rw [← WeierstrassCurve.integralModel_Δ_eq (PadicInt p) W] at hv
  have hu : IsUnit ((W.integralModel (PadicInt p)).Δ) := by
    have hn := (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp hv
    change (W.integralModel (PadicInt p)).Δ ∉ IsLocalRing.maximalIdeal (PadicInt p) at hn
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hn
  have hnorm : ‖W.Δ‖ = 1 := by
    rw [← WeierstrassCurve.integralModel_Δ_eq (PadicInt p) W]
    exact PadicInt.isUnit_iff.mp hu
  have hnz : W.Δ ≠ 0 := by intro hz; simpa [hz] using hnorm
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (p:ℝ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  rw [Padic.norm_eq_zpow_neg_valuation hnz] at hnorm
  have he : (p:ℝ)^(-W.Δ.valuation) = (p:ℝ)^(0:ℤ) := by simpa using hnorm
  have hh := (zpow_right_inj₀ hp hp1).mp he
  omega

theorem good_forces_divisibility
    (h : ((E (Padic p)).minimal (PadicInt p)).HasGoodReduction (PadicInt p)) :
    (12:ℤ) ∣ (padicValInt p (-432):ℤ) := by
  let C := ((E (Padic p)).exists_isMinimal (PadicInt p)).choose
  have hz := good_val_zero p _ h
  have hd : ((E (Padic p)).minimal (PadicInt p)).Δ =
      ((C.u⁻¹ : (Padic p)ˣ) : Padic p)^12 * (-432:Padic p) := by
    simp only [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ, disc, C]
  rw [hd, Padic.valuation_mul (pow_ne_zero _ (Units.ne_zero _)) (by norm_num),
    Padic.valuation_pow] at hz
  have hv : (-432:Padic p).valuation = (padicValInt p (-432):ℤ) := by
    simpa using Padic.valuation_intCast (p:=p) (-432)
  rw [hv] at hz
  norm_num at hz
  exact ⟨((C.u : Padic p).valuation),by linarith⟩

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem bad_two : ¬ ((E (Padic 2)).minimal (PadicInt 2)).HasGoodReduction (PadicInt 2) := by
  intro h
  have hd := good_forces_divisibility 2 h
  have hv : padicValInt 2 (-432) = 4 := by
    change padicValNat 2 432 = 4
    have hl : 4 ≤ padicValNat 2 432 :=
      (padicValNat_dvd_iff_le (p:=2) (a:=432) (by decide)).mp (by decide)
    have hn : ¬ 5 ≤ padicValNat 2 432 := by
      intro hh
      have hd := (padicValNat_dvd_iff_le (p:=2) (a:=432) (by decide)).mpr hh
      norm_num at hd
    omega
  rw [hv] at hd
  norm_num at hd
theorem bad_three : ¬ ((E (Padic 3)).minimal (PadicInt 3)).HasGoodReduction (PadicInt 3) := by
  intro h
  have hd := good_forces_divisibility 3 h
  have hv : padicValInt 3 (-432) = 3 := by
    change padicValNat 3 432 = 3
    have hl : 3 ≤ padicValNat 3 432 :=
      (padicValNat_dvd_iff_le (p:=3) (a:=432) (by decide)).mp (by decide)
    have hn : ¬ 4 ≤ padicValNat 3 432 := by
      intro hh
      have hd := (padicValNat_dvd_iff_le (p:=3) (a:=432) (by decide)).mpr hh
      norm_num at hd
    omega
  rw [hv] at hd
  norm_num at hd

theorem local_two : (E (Padic 2)).localPolynomial (PadicInt 2) = 1 := by
  have hs : ¬ ((E (Padic 2)).minimal (PadicInt 2)).HasSplitMultiplicativeReduction (PadicInt 2) :=
    fun h => not_mult 2 h.toHasMultiplicativeReduction
  simp [WeierstrassCurve.localPolynomial, bad_two, not_mult, hs]
theorem local_three : (E (Padic 3)).localPolynomial (PadicInt 3) = 1 := by
  have hs : ¬ ((E (Padic 3)).minimal (PadicInt 3)).HasSplitMultiplicativeReduction (PadicInt 3) :=
    fun h => not_mult 3 h.toHasMultiplicativeReduction
  simp [WeierstrassCurve.localPolynomial, bad_three, not_mult, hs]
#print axioms local_two
#print axioms local_three

theorem baseChange_E : (E ℚ).baseChange (Padic p) = E (Padic p) := by
  ext <;> simp [E, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem official_two (s : ℂ) :
    OAI.NumberTheory.EllipticRank.localFactor (E ℚ) s ⟨2,by decide⟩ = 1 := by
  simp [OAI.NumberTheory.EllipticRank.localFactor, baseChange_E, local_two]

theorem official_three (s : ℂ) :
    OAI.NumberTheory.EllipticRank.localFactor (E ℚ) s ⟨3,by decide⟩ = 1 := by
  simp [OAI.NumberTheory.EllipticRank.localFactor, baseChange_E, local_three]

-- Executable coefficient data, certified against the native minimal-model definition.
def badCoefficient (n : ℕ) : ℤ := if n = 0 then 1 else 0

theorem badCoefficient_correct (q : ℕ) [Fact q.Prime] (hq : q = 2 ∨ q = 3) (n : ℕ) :
    (((E ℚ).baseChange (Padic q)).localPolynomial (PadicInt q)).coeff n = badCoefficient n := by
  rw [baseChange_E]
  rcases hq with rfl | rfl
  · rw [local_two]; simp [badCoefficient, Polynomial.coeff_one]
  · rw [local_three]; simp [badCoefficient, Polynomial.coeff_one]

#eval (List.range 4).map badCoefficient
#print axioms official_two
#print axioms official_three
#print axioms badCoefficient_correct
end KhawwamConcreteLocal
