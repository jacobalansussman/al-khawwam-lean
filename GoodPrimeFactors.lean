import PointCountTransport
open WeierstrassCurve Polynomial
namespace KhawwamGoodFactors
variable (p : ℕ) [Fact p.Prime]

theorem card_residue :
    Nat.card (IsLocalRing.ResidueField (PadicInt p)) = p := by
  rw [Nat.card_congr (PadicInt.residueField (p:=p)).toEquiv]
  simpa only [Nat.card_eq_fintype_card] using ZMod.card p

theorem card_minimal_reduction (W0 : WeierstrassCurve (PadicInt p)) (hu : IsUnit W0.Δ) :
    Nat.card (((W0.baseChange (Padic p)).minimal (PadicInt p)).reduction (PadicInt p)).toAffine.Point =
      Nat.card ((W0.map (IsLocalRing.residue (PadicInt p))).map
        (PadicInt.residueField (p:=p)).toRingHom).toAffine.Point := by
  letI : W0.IsElliptic := ⟨hu⟩
  obtain ⟨D,hD⟩ := KhawwamGoodReduction.reduction_change p W0 hu
  rw [hD,KhawwamPointCount.card_change]
  exact KhawwamPointCount.card_map _ PadicInt.residueField

theorem localPolynomial_good (W0 : WeierstrassCurve (PadicInt p)) (hu : IsUnit W0.Δ) :
    (W0.baseChange (Padic p)).localPolynomial (PadicInt p) =
      1 - C ((p:ℤ)+1 - (Nat.card ((W0.map (IsLocalRing.residue (PadicInt p))).map
        (PadicInt.residueField (p:=p)).toRingHom).toAffine.Point : ℤ)) * X +
        C (p:ℤ) * X^2 := by
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos (KhawwamGoodReduction.minimal_good p W0 hu)]
  rw [card_residue,card_minimal_reduction p W0 hu]

noncomputable def integralOne : WeierstrassCurve (PadicInt p) := ⟨0,0,0,0,1⟩
theorem discOne : (integralOne p).Δ = -432 := by
  norm_num [integralOne,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

theorem unitOne (h2 : p ≠ 2) (h3 : p ≠ 3) : IsUnit (integralOne p).Δ := by
  have hnd : ¬ p ∣ 432 := by
    intro hd
    have hp := (Fact.out : p.Prime)
    have hd' : p ∣ 2^4*3^3 := by norm_num at *; exact hd
    rcases hp.dvd_mul.mp hd' with ha | hb
    · have hh := hp.dvd_of_dvd_pow ha
      have := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hh
      rcases this with he | he
      · exact hp.ne_one he
      · exact h2 he
    · have hh := hp.dvd_of_dvd_pow hb
      have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hh
      rcases this with he | he
      · exact hp.ne_one he
      · exact h3 he
  by_contra hu
  have hm : (integralOne p).Δ ∈ IsLocalRing.maximalIdeal (PadicInt p) := by
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using hu
  rw [← PadicInt.ker_toZMod] at hm
  have hz := (RingHom.mem_ker).mp hm
  rw [discOne] at hz
  have hz' : (432 : ZMod p) = 0 := by simpa only [map_neg,map_ofNat,neg_eq_zero] using hz
  exact hnd ((ZMod.natCast_eq_zero_iff 432 p).mp hz')

def countOne : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun xy => xy.2^2 = xy.1^3+1)).card + 1

theorem countOne_correct (h2 : p ≠ 2) (h3 : p ≠ 3) :
    Nat.card (KhawwamConcreteLocal.E (ZMod p)).toAffine.Point = countOne p := by
  classical
  letI : (integralOne p).IsElliptic := ⟨unitOne p h2 h3⟩
  have he : (integralOne p).map PadicInt.toZMod = KhawwamConcreteLocal.E (ZMod p) := by
    ext <;> simp [integralOne,KhawwamConcreteLocal.E,WeierstrassCurve.map]
  have hei : (KhawwamConcreteLocal.E (ZMod p)).IsElliptic := by
    rw [← he]; infer_instance
  letI := hei
  rw [Nat.card_congr (KhawwamConcreteLocal.E (ZMod p)).toAffine.pointEquiv]
  change Nat.card (Option {xy : ZMod p × ZMod p //
    (KhawwamConcreteLocal.E (ZMod p)).toAffine.Equation xy.1 xy.2}) = countOne p
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype,countOne,Affine.equation_iff,KhawwamConcreteLocal.E]

theorem concrete_good (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ((KhawwamConcreteLocal.E ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) =
      1-C ((p:ℤ)+1-(countOne p:ℤ))*X+C (p:ℤ)*X^2 := by
  have h := localPolynomial_good p (integralOne p) (unitOne p h2 h3)
  have he : (integralOne p).baseChange (Padic p) =
      (KhawwamConcreteLocal.E ℚ).baseChange (Padic p) := by
    ext <;> simp [integralOne,KhawwamConcreteLocal.E,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hr : ((integralOne p).map (IsLocalRing.residue (PadicInt p))).map
      (PadicInt.residueField (p:=p)).toRingHom = KhawwamConcreteLocal.E (ZMod p) := by
    ext <;> simp [integralOne,KhawwamConcreteLocal.E,WeierstrassCurve.map]
  rw [he,hr,countOne_correct p h2 h3] at h
  exact h

#print axioms concrete_good
#eval letI : Fact (Nat.Prime 5) := ⟨by decide⟩; countOne 5
#eval letI : Fact (Nat.Prime 7) := ⟨by decide⟩; countOne 7
#eval letI : Fact (Nat.Prime 11) := ⟨by decide⟩; countOne 11
end KhawwamGoodFactors
