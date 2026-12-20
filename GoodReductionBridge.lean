import ConcreteLocalFactors
import Mathlib.NumberTheory.Padics.RingHoms
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
namespace KhawwamGoodReduction
variable (p : ℕ) [Fact p.Prime]
variable (W0 : WeierstrassCurve (PadicInt p))

instance integral_base : IsIntegral (PadicInt p) (W0.baseChange (Padic p)) :=
  ⟨⟨W0,rfl⟩⟩

theorem disc_unit_val (hu : IsUnit W0.Δ) :
    valuation (Padic p) (maximalIdeal (PadicInt p))
      (W0.baseChange (Padic p)).Δ = 1 := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  apply (valuation_eq_one_iff_notMem _).mpr
  change W0.Δ ∉ IsLocalRing.maximalIdeal (PadicInt p)
  simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using hu

theorem original_good (hu : IsUnit W0.Δ) :
    (W0.baseChange (Padic p)).HasGoodReduction (PadicInt p) := by
  have hv := disc_unit_val p W0 hu
  have haux : (valuation_Δ_aux (PadicInt p) (W0.baseChange (Padic p)) : WithZero (Multiplicative ℤ)) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, hv]
  have hm : IsMinimal (PadicInt p) (W0.baseChange (Padic p)) := by
    constructor
    constructor
    · simpa using (inferInstance : IsIntegral (PadicInt p) (W0.baseChange (Padic p)))
    · intro C hC hle
      apply Subtype.coe_le_coe.mp
      simpa only [one_smul,haux] using
        (valuation_Δ_aux (PadicInt p) (C • W0.baseChange (Padic p))).property
  letI := hm
  exact ⟨hv⟩

theorem minimal_good (hu : IsUnit W0.Δ) :
    ((W0.baseChange (Padic p)).minimal (PadicInt p)).HasGoodReduction (PadicInt p) := by
  let W := W0.baseChange (Padic p)
  let M := W.minimal (PadicInt p)
  let C := (W.exists_isMinimal (PadicInt p)).choose
  have hback : C⁻¹ • M = W := by
    simp [M,WeierstrassCurve.minimal,C,← mul_smul]
  have hb : IsIntegral (PadicInt p) (C⁻¹ • M) := by rw [hback]; infer_instance
  have hv : (valuation_Δ_aux (PadicInt p) (C⁻¹ • M) : WithZero (Multiplicative ℤ)) = 1 := by
    rw [hback,valuation_Δ_aux_eq_of_isIntegral]
    exact disc_unit_val p W0 hu
  have hle : valuation_Δ_aux (PadicInt p) ((1:VariableChange (Padic p)) • M) ≤
      valuation_Δ_aux (PadicInt p) (C⁻¹ • M) := by
    apply Subtype.coe_le_coe.mp
    rw [hv]
    exact (valuation_Δ_aux (PadicInt p) ((1:VariableChange (Padic p)) • M)).property
  have hh := (IsMinimal.val_Δ_maximal (R:=PadicInt p) (W:=M)).2 hb hle
  have hvM : (valuation_Δ_aux (PadicInt p) M : WithZero (Multiplicative ℤ)) = 1 := by
    have hh' := Subtype.coe_le_coe.mpr hh
    simp only [one_smul,hv] at hh'
    exact le_antisymm (valuation_Δ_aux (PadicInt p) M).property hh'
  constructor
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  exact hvM

theorem integral_change (hu : IsUnit W0.Δ) :
    ∃ D : VariableChange (PadicInt p),
      D.baseChange (Padic p) • W0.baseChange (Padic p) =
        (W0.baseChange (Padic p)).minimal (PadicInt p) := by
  let W := W0.baseChange (Padic p)
  let C := (W.exists_isMinimal (PadicInt p)).choose
  have hzero := KhawwamConcreteLocal.good_val_zero p _ (minimal_good p W0 hu)
  have hzero0 := KhawwamConcreteLocal.good_val_zero p _ (original_good p W0 hu)
  have hnz : W.Δ ≠ 0 := by
    have hg := original_good p W0 hu
    intro he
    have hh := hg.goodReduction
    change valuation (Padic p) (maximalIdeal (PadicInt p)) W.Δ = 1 at hh
    simp [he] at hh
  change (C • W).Δ.valuation = 0 at hzero
  rw [variableChange_Δ,Padic.valuation_mul (pow_ne_zero _ (Units.ne_zero _)) hnz,
    Padic.valuation_pow] at hzero
  change W.Δ.valuation = 0 at hzero0
  rw [hzero0] at hzero
  have huv : ((C.u:Padic p)).valuation = 0 := by
    norm_num at hzero
    omega
  have hnorm : ‖(C.u:Padic p)‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (Units.ne_zero _),huv]
    simp
  let u0 : PadicInt p := ⟨(C.u:Padic p),hnorm.le⟩
  have hunit : IsUnit u0 := PadicInt.isUnit_iff.mpr hnorm
  obtain ⟨u,huu⟩ := hunit
  have hcu : algebraMap (PadicInt p) (Padic p) (u:PadicInt p) = (C.u:Padic p) := by
    rw [huu]
    rfl
  obtain ⟨D,hD⟩ := WeierstrassCurve.variableChange_integral_of_u_integral
    (R:=PadicInt p) (W:=W) (W':=W.minimal (PadicInt p)) (CK:=C) rfl hcu
  exact ⟨D,by rw [hD]; rfl⟩

theorem reduction_change (hu : IsUnit W0.Δ) :
    ∃ D : VariableChange (PadicInt p),
      ((W0.baseChange (Padic p)).minimal (PadicInt p)).reduction (PadicInt p) =
        (D.map (IsLocalRing.residue (PadicInt p))) •
          (W0.map (IsLocalRing.residue (PadicInt p))) := by
  obtain ⟨D,hD⟩ := integral_change p W0 hu
  have he : (((W0.baseChange (Padic p)).minimal (PadicInt p)).integralModel (PadicInt p)) =
      D • W0 := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective (PadicInt p) (Padic p))
    dsimp only
    rw [← WeierstrassCurve.map_variableChange]
    change _ = D.baseChange (Padic p) • W0.baseChange (Padic p)
    exact (WeierstrassCurve.baseChange_integralModel_eq (PadicInt p) _).trans hD.symm
  exact ⟨D,by rw [WeierstrassCurve.reduction,he,← WeierstrassCurve.map_variableChange]⟩

#print axioms integral_change
#print axioms reduction_change
end KhawwamGoodReduction
