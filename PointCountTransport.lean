import GoodReductionBridge
namespace KhawwamPointCount
open WeierstrassCurve
variable {K : Type*} [Field K]
def coordinateEquiv (C : VariableChange K) : (K × K) ≃ (K × K) where
  toFun xy := ((C.u:K)^2*xy.1+C.r,
    (C.u:K)^3*xy.2+C.s*(C.u:K)^2*xy.1+C.t)
  invFun xy := ((xy.1-C.r)/(C.u:K)^2,
    (xy.2-C.s*(xy.1-C.r)-C.t)/(C.u:K)^3)
  left_inv xy := by
    ext <;> dsimp <;> field_simp <;> ring
  right_inv xy := by
    ext <;> dsimp <;> field_simp <;> ring

theorem equation_transport (W : WeierstrassCurve K) (C : VariableChange K) (xy : K × K) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (coordinateEquiv C xy).1 (coordinateEquiv C xy).2 := by
  have hp : W.toAffine.polynomial.evalEval (coordinateEquiv C xy).1 (coordinateEquiv C xy).2 =
      (C.u:K)^6 * (C • W).toAffine.polynomial.evalEval xy.1 xy.2 := by
    simp only [Affine.evalEval_polynomial,coordinateEquiv,Equiv.coe_fn_mk,
      variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
      variableChange_a₆,Units.val_inv_eq_inv_val]
    field_simp
    ring
  unfold Affine.Equation
  rw [hp,mul_eq_zero]
  simp [pow_ne_zero _ (Units.ne_zero C.u)]

noncomputable def changePointEquiv (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) : (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquiv (coordinateEquiv C) (equation_transport W C)).optionCongr.trans
      W.toAffine.pointEquiv.symm)

theorem card_change (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr (changePointEquiv W C)

variable {F : Type*} [Field F]
noncomputable def mapPointEquiv (W : WeierstrassCurve K) [W.IsElliptic]
    (e : K ≃+* F) : W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point := by
  letI : (W.map e.toRingHom).IsElliptic := by infer_instance
  refine W.toAffine.pointEquiv.trans
    ((Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) ?_).optionCongr.trans
      (W.map e.toRingHom).toAffine.pointEquiv.symm)
  intro xy
  exact (W.toAffine.map_equation e.injective xy.1 xy.2).symm

theorem card_map (W : WeierstrassCurve K) [W.IsElliptic] (e : K ≃+* F) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point :=
  Nat.card_congr (mapPointEquiv W e)
#print axioms card_change
#print axioms card_map
end KhawwamPointCount
