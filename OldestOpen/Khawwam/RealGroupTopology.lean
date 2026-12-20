import OldestOpen.Khawwam.GlobalContinuity
import Mathlib.Topology.Algebra.Group.Basic

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

@[instance_reducible]
noncomputable def realPointTopology (B : ℝ) (hB : B ≠ 0) :
    TopologicalSpace (realShortCurve B).Point :=
  TopologicalSpace.induced (pointChartEquiv B hB) inferInstance

noncomputable def realPointChartHomeomorph (B : ℝ) (hB : B ≠ 0) :
    letI := realPointTopology B hB
    (realShortCurve B).Point ≃ₜ OnePoint ℝ := by
  letI := realPointTopology B hB
  exact {
    toEquiv := pointChartEquiv B hB
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      apply continuous_induced_rng.mpr
      change Continuous (fun p => pointChartEquiv B hB ((pointChartEquiv B hB).symm p))
      simp only [Equiv.apply_symm_apply]
      fun_prop }

theorem pointChartEquiv_neg (B : ℝ) (hB : B ≠ 0) (P : (realShortCurve B).Point) :
    pointChartEquiv B hB (-P) = (Homeomorph.neg ℝ).onePointCongr (pointChartEquiv B hB P) := by
  simp only [pointChartEquiv_apply]
  cases P with
  | zero => rfl
  | some x y h =>
    change ((realShortCurve B).negY x y : OnePoint ℝ) = ((-y : ℝ) : OnePoint ℝ)
    simp [realShortCurve,WeierstrassCurve.Affine.negY]

theorem realPoint_continuous_add (B : ℝ) (hB : B ≠ 0) :
    letI := realPointTopology B hB
    Continuous (fun p : (realShortCurve B).Point × (realShortCurve B).Point => p.1+p.2) := by
  letI := realPointTopology B hB
  let e := realPointChartHomeomorph B hB
  have hc : Continuous (fun p : (realShortCurve B).Point × (realShortCurve B).Point =>
      (e p.1,e p.2)) :=
    (e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)
  have h := e.symm.continuous.comp ((chartAdd_continuous B hB).comp hc)
  change Continuous (fun p : (realShortCurve B).Point × (realShortCurve B).Point =>
    (pointChartEquiv B hB).symm (pointChartEquiv B hB
      ((pointChartEquiv B hB).symm (pointChartEquiv B hB p.1) +
       (pointChartEquiv B hB).symm (pointChartEquiv B hB p.2)))) at h
  simpa only [Equiv.symm_apply_apply] using h

theorem realPoint_continuous_neg (B : ℝ) (hB : B ≠ 0) :
    letI := realPointTopology B hB
    Continuous (fun P : (realShortCurve B).Point => -P) := by
  letI := realPointTopology B hB
  apply continuous_induced_rng.mpr
  change Continuous (fun P => pointChartEquiv B hB (-P))
  simp only [pointChartEquiv_neg]
  exact (Homeomorph.neg ℝ).onePointCongr.continuous.comp
    (realPointChartHomeomorph B hB).continuous

theorem realPoint_isTopologicalAddGroup (B : ℝ) (hB : B ≠ 0) :
    letI := realPointTopology B hB
    IsTopologicalAddGroup (realShortCurve B).Point := by
  letI := realPointTopology B hB
  exact { continuous_add := realPoint_continuous_add B hB,
          continuous_neg := realPoint_continuous_neg B hB }

end OldestOpen.Khawwam
