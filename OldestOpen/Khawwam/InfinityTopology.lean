import OldestOpen.Khawwam.RealLocus
import Mathlib.Topology.Compactification.OnePoint.Sphere

open Filter Topology
open scoped OnePoint
namespace OldestOpen.Khawwam

abbrev CompactRealLocus (B : ℝ) := OnePoint (RealMordellLocus B)

noncomputable def compactRealLocusHomeomorph (B : ℝ) :
    CompactRealLocus B ≃ₜ OnePoint ℝ := (realLocusHomeomorph B).onePointCongr

theorem compactRealLocus_compact (B : ℝ) : CompactSpace (CompactRealLocus B) := inferInstance

theorem compactRealLocus_connected (B : ℝ) : ConnectedSpace (CompactRealLocus B) :=
  (compactRealLocusHomeomorph B).connectedSpace_iff.mpr inferInstance

/-- A homeomorphism of spaces only: not an additive circle uniformisation. -/
noncomputable def compactRealLocusSphere (B : ℝ) :
    CompactRealLocus B ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (compactRealLocusHomeomorph B).trans
    (onePointEquivSphereOfFinrankEq (V := ℝ) (ι := Fin 2) (by simp))

/-- Reciprocal y-coordinate, with value zero at infinity. This is a topological
coordinate candidate, not the smooth projective uniformizer. -/
noncomputable def reciprocalCoordinate : OnePoint ℝ → ℝ
  | none => 0
  | some y => y⁻¹

theorem reciprocalCoordinate_continuousAt_infty :
    ContinuousAt reciprocalCoordinate (∞ : OnePoint ℝ) := by
  apply OnePoint.continuousAt_infty'.mpr
  change Tendsto (fun y : ℝ => y⁻¹) (coclosedCompact ℝ) (𝓝 0)
  rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]
  exact tendsto_inv_atBot_zero.sup tendsto_inv_atTop_zero

theorem reciprocalCoordinate_injOn :
    Set.InjOn reciprocalCoordinate {p : OnePoint ℝ | p ≠ (0 : ℝ)} := by
  intro p hp q hq h
  cases p with
  | infty =>
    cases q with
    | infty => rfl
    | coe y =>
      have hy : y ≠ 0 := by simpa using hq
      have : y⁻¹ = 0 := h.symm
      exact False.elim (hy (inv_eq_zero.mp this))
  | coe x =>
    cases q with
    | infty =>
      have hx : x ≠ 0 := by simpa using hp
      have : x⁻¹ = 0 := h
      exact False.elim (hx (inv_eq_zero.mp this))
    | coe y =>
      have hh : x⁻¹ = y⁻¹ := h
      exact congrArg some (inv_injective hh)

theorem reciprocalCoordinate_continuousOn :
    ContinuousOn reciprocalCoordinate {p : OnePoint ℝ | p ≠ (0 : ℝ)} := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  cases p with
  | infty => exact reciprocalCoordinate_continuousAt_infty
  | coe y =>
    apply OnePoint.continuousAt_coe.mpr
    change ContinuousAt (fun z : ℝ => z⁻¹) y
    exact continuousAt_id.inv₀ (by simpa using hp)

theorem reciprocalCoordinate_domain_nhds :
    {p : OnePoint ℝ | p ≠ (0 : ℝ)} ∈ 𝓝 (∞ : OnePoint ℝ) := by
  exact isOpen_compl_singleton.mem_nhds (by simp)

noncomputable def infinityCoordinate (B : ℝ) : CompactRealLocus B → ℝ :=
  reciprocalCoordinate ∘ compactRealLocusHomeomorph B

theorem infinityCoordinate_continuousAt_infty (B : ℝ) :
    ContinuousAt (infinityCoordinate B) (∞ : CompactRealLocus B) := by
  exact reciprocalCoordinate_continuousAt_infty.comp
    (compactRealLocusHomeomorph B).continuous.continuousAt

/-- In the projective chart Y≠0, the usual parameters t=-X/Y and w=-Z/Y
satisfy w=t³+B w³. This is an algebraic identity, not a chart theorem. -/
theorem infinity_chart_equation (B x y : ℝ) (hy : y ≠ 0)
    (he : y ^ 2 = x ^ 3 + B) :
    -1 / y = (-x / y) ^ 3 + B * (-1 / y) ^ 3 := by
  field_simp
  nlinarith [he]

/-- The exact affine chord formula on a short real model. -/
def realShortCurve (B : ℝ) : WeierstrassCurve.Affine ℝ := ⟨0, 0, 0, 0, B⟩

theorem realShortCurve_isElliptic (B : ℝ) (hB : B ≠ 0) :
    (realShortCurve B).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  have hd : (realShortCurve B).Δ = -432 * B ^ 2 := by
    simp only [realShortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hd]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hB)

theorem realShortCurve_equation (B x y : ℝ) :
    (realShortCurve B).Equation x y ↔ y ^ 2 = x ^ 3 + B := by
  simp [realShortCurve, WeierstrassCurve.Affine.equation_iff]

/-- Identifies the algebraic point type, including its zero point, with the
compactification as a set. Addition continuity is not asserted. -/
noncomputable def realPointCompactEquiv (B : ℝ) (hB : B ≠ 0) :
    (realShortCurve B).Point ≃ CompactRealLocus B := by
  let := realShortCurve_isElliptic B hB
  exact {
    toFun := fun (P : (realShortCurve B).Point) => by
      cases P with
      | zero => exact ∞
      | some x y h => exact OnePoint.some (⟨(x,y), (realShortCurve_equation B x y).mp
          ((realShortCurve B).equation_iff_nonsingular.mpr h)⟩ : RealMordellLocus B)
    invFun := fun (p : CompactRealLocus B) => by
      cases p with
      | none => exact 0
      | some r =>
        exact WeierstrassCurve.Affine.Point.some r.val.1 r.val.2
          ((realShortCurve B).equation_iff_nonsingular.mp
            ((realShortCurve_equation B _ _).mpr r.property))
    left_inv := by intro P; cases P <;> rfl
    right_inv := by intro p; cases p <;> rfl }

noncomputable def secantCoordinates (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  let l := (p.1.2 - p.2.2) / (p.1.1 - p.2.1)
  ((realShortCurve B).addX p.1.1 p.2.1 l,
    (realShortCurve B).addY p.1.1 p.2.1 p.1.2 l)

theorem secantCoordinates_continuousAt (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ))
    (hx : p.1.1 ≠ p.2.1) : ContinuousAt (secantCoordinates B) p := by
  have hd : p.1.1 - p.2.1 ≠ 0 := sub_ne_zero.mpr hx
  change ContinuousAt (fun q => secantCoordinates B q) p
  simp only [secantCoordinates, realShortCurve, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY]
  fun_prop (disch := assumption)

theorem secantCoordinates_eq_library_slope (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ))
    (hx : p.1.1 ≠ p.2.1) : secantCoordinates B p =
    ((realShortCurve B).addX p.1.1 p.2.1
      ((realShortCurve B).slope p.1.1 p.2.1 p.1.2 p.2.2),
     (realShortCurve B).addY p.1.1 p.2.1 p.1.2
      ((realShortCurve B).slope p.1.1 p.2.1 p.1.2 p.2.2)) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  rfl

end OldestOpen.Khawwam
