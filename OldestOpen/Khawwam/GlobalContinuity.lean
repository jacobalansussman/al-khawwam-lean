import OldestOpen.Khawwam.InfinityAddition

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

theorem not_vertical_of_y_sum_ne (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ))
    (hy : p.1.2+p.2.2 ≠ 0) : ¬ IsVerticalPair B p := by
  intro h
  have hh := h.2
  simp only [realShortCurve, WeierstrassCurve.Affine.negY,zero_mul,sub_zero] at hh
  apply hy
  linarith

/-- Assembly of every finite-input limit case. -/
theorem finite_pair_compactSumY_tendsto {α : Type*} {l : Filter α}
    (B : ℝ) (hB : B ≠ 0) (x₁ y₁ x₂ y₂ : ℝ) (p : α → (ℝ × ℝ) × (ℝ × ℝ))
    (hp : Tendsto p l (𝓝 ((x₁,y₁),(x₂,y₂))))
    (he₁ : ∀ᶠ t in l, (p t).1.2^2=(p t).1.1^3+B)
    (he₂ : ∀ᶠ t in l, (p t).2.2^2=(p t).2.1^3+B)
    (hq₁ : y₁^2=x₁^3+B) (hq₂ : y₂^2=x₂^3+B) :
    Tendsto (fun t => compactSumY B (p t)) l
      (𝓝 (compactSumY B ((x₁,y₁),(x₂,y₂)))) := by
  classical
  by_cases hy : y₁+y₂=0
  · have hye : y₂ = -y₁ := by linarith
    subst y₂
    have hxe : x₁=x₂ := (Odd.strictMono_pow (by decide : Odd 3)).injective (by nlinarith [hq₁,hq₂])
    subst x₂
    have hv : IsVerticalPair B ((x₁,y₁),(x₁,-y₁)) := by
      refine ⟨rfl,?_⟩
      simp [realShortCurve,WeierstrassCurve.Affine.negY]
    have hout : compactSumY B ((x₁,y₁),(x₁,-y₁)) = ∞ := by simp only [compactSumY,ite_eq_left hv]
    rw [hout]
    by_cases hz : y₁=0
    · subst y₁
      have hx : x₁ ≠ 0 := by intro h; subst x₁; simp at hq₁; exact hB hq₁.symm
      exact orderTwo_compactSumY_tendsto B x₁ hx p (by simpa using hp) he₁ he₂
    · exact opposite_compactSumY_tendsto B x₁ y₁ hz p hp he₁ he₂
  · have hv := not_vertical_of_y_sum_ne B ((x₁,y₁),(x₂,y₂)) hy
    have hout : compactSumY B ((x₁,y₁),(x₂,y₂)) =
        ((librarySumCoordinates B ((x₁,y₁),(x₂,y₂))).2 : OnePoint ℝ) := by
      simp only [compactSumY,ite_eq_right hv]
    rw [hout]
    have ht := librarySumCoordinates_tendsto B p ((x₁,y₁),(x₂,y₂)) hp he₁ he₂ hq₁ hq₂ hy
    have hty : Tendsto (fun t => ((librarySumCoordinates B (p t)).2 : OnePoint ℝ)) l
        (𝓝 ((librarySumCoordinates B ((x₁,y₁),(x₂,y₂))).2 : OnePoint ℝ)) :=
      (OnePoint.continuous_coe.comp continuous_snd).continuousAt.tendsto.comp ht
    have hs : Tendsto (fun t => (p t).1.2+(p t).2.2) l (𝓝 (y₁+y₂)) :=
      (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2+q.2.2) by
        fun_prop).continuousAt.tendsto.comp hp
    apply hty.congr'
    filter_upwards [hs.eventually (eventually_ne_nhds hy)] with t ht
    simp only [compactSumY,ite_eq_right (not_vertical_of_y_sum_ne B (p t) ht)]

noncomputable def pointChartEquiv (B : ℝ) (hB : B ≠ 0) :
    (realShortCurve B).Point ≃ OnePoint ℝ :=
  (realPointCompactEquiv B hB).trans (compactRealLocusHomeomorph B).toEquiv

theorem pointChartEquiv_apply (B : ℝ) (hB : B ≠ 0) (P : (realShortCurve B).Point) :
    pointChartEquiv B hB P = realPointYChart B P :=
  (realPointYChart_eq_compactChart B hB P).symm

noncomputable def chartAdd (B : ℝ) (hB : B ≠ 0) (p q : OnePoint ℝ) : OnePoint ℝ :=
  pointChartEquiv B hB ((pointChartEquiv B hB).symm p + (pointChartEquiv B hB).symm q)

theorem chartAdd_comm (B : ℝ) (hB : B ≠ 0) (p q : OnePoint ℝ) :
    chartAdd B hB p q = chartAdd B hB q p := by simp only [chartAdd,add_comm]

theorem chartAdd_infty_left (B : ℝ) (hB : B ≠ 0) (p : OnePoint ℝ) :
    chartAdd B hB ∞ p = p := by
  have hz : (pointChartEquiv B hB).symm ∞ = 0 := rfl
  simp only [chartAdd,hz,zero_add,Equiv.apply_symm_apply]

theorem chartAdd_infty_right (B : ℝ) (hB : B ≠ 0) (p : OnePoint ℝ) :
    chartAdd B hB p ∞ = p := by rw [chartAdd_comm,chartAdd_infty_left]

noncomputable def affineFromY (B y : ℝ) : ℝ × ℝ := ((realLocusHomeomorph B).symm y).val

theorem affineFromY_y (B y : ℝ) : (affineFromY B y).2 = y := rfl

theorem affineFromY_equation (B y : ℝ) :
    (affineFromY B y).2^2=(affineFromY B y).1^3+B := ((realLocusHomeomorph B).symm y).property

theorem affineFromY_continuous (B : ℝ) : Continuous (affineFromY B) :=
  continuous_subtype_val.comp (realLocusHomeomorph B).symm.continuous

theorem chartAdd_coe_coe (B : ℝ) (hB : B ≠ 0) (u v : ℝ) :
    chartAdd B hB u v = compactSumY B (affineFromY B u,affineFromY B v) := by
  rw [chartAdd,pointChartEquiv_apply]
  exact realPointYChart_add_some B _ _ _ _ _ _

theorem affineFromY_eq (B y : ℝ) : affineFromY B y = (realCubeOrderIso.symm (y^2-B),y) := rfl

theorem chartAdd_finite_continuous (B : ℝ) (hB : B ≠ 0) :
    Continuous (fun z : ℝ × ℝ => chartAdd B hB z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp : Tendsto (fun t : ℝ × ℝ => (affineFromY B t.1,affineFromY B t.2))
      (𝓝 z) (𝓝 (affineFromY B z.1,affineFromY B z.2)) :=
    ((affineFromY_continuous B).comp continuous_fst |>.prodMk
      ((affineFromY_continuous B).comp continuous_snd)).continuousAt.tendsto
  simpa only [chartAdd_coe_coe,ContinuousAt,affineFromY_eq] using
    finite_pair_compactSumY_tendsto B hB _ _ _ _ _ hp
      (Eventually.of_forall fun t => affineFromY_equation B t.1)
      (Eventually.of_forall fun t => affineFromY_equation B t.2)
      (affineFromY_equation B z.1) (affineFromY_equation B z.2)

theorem chartAdd_finite_infty (B : ℝ) (hB : B ≠ 0) (a : ℝ) :
    Tendsto (fun y : ℝ => chartAdd B hB a y) (coclosedCompact ℝ) (𝓝 (a : OnePoint ℝ)) := by
  have h := finite_infinity_compact_chart_tendsto B (affineFromY B a).1 a
    (fun _ : ℝ => (affineFromY B a).1) (fun _ => a)
    (fun y => (affineFromY B y).1) (fun y => y)
    tendsto_const_nhds tendsto_const_nhds OnePoint.tendsto_coe_infty
    (Eventually.of_forall fun y => affineFromY_equation B y)
    (Eventually.of_forall fun _ => affineFromY_equation B a)
  simpa only [chartAdd_coe_coe,affineFromY_eq] using h

theorem chartAdd_left_continuous (B : ℝ) (hB : B ≠ 0) (p : OnePoint ℝ) :
    Continuous (chartAdd B hB p) := by
  cases p using OnePoint.rec with
  | infty =>
    change Continuous (fun p => chartAdd B hB ∞ p)
    simp only [chartAdd_infty_left]
    fun_prop
  | coe a =>
    apply (OnePoint.continuous_iff _).mpr
    constructor
    · simpa only [chartAdd_infty_right] using chartAdd_finite_infty B hB a
    · have hc : Continuous (fun y : ℝ => (a,y)) := continuous_const.prodMk continuous_id
      simpa only [Function.comp_def] using (chartAdd_finite_continuous B hB).comp hc

theorem chartAdd_right_continuous (B : ℝ) (hB : B ≠ 0) (p : OnePoint ℝ) :
    Continuous (fun q => chartAdd B hB q p) := by
  simpa only [chartAdd_comm B hB _ p] using chartAdd_left_continuous B hB p

theorem chartAdd_affine_finite_infty {α : Type*} {l : Filter α}
    (B : ℝ) (hB : B ≠ 0) (a : ℝ) (u v : α → ℝ)
    (hu : Tendsto u l (𝓝 a))
    (hv : Tendsto (fun t => (v t : OnePoint ℝ)) l (𝓝 ∞)) :
    Tendsto (fun t => chartAdd B hB (u t) (v t)) l (𝓝 (a : OnePoint ℝ)) := by
  have hcoord := (affineFromY_continuous B).continuousAt.tendsto.comp hu
  have h := finite_infinity_compact_chart_tendsto B (affineFromY B a).1 a
    (fun t => (affineFromY B (u t)).1) u
    (fun t => (affineFromY B (v t)).1) v (continuous_fst.continuousAt.tendsto.comp hcoord) hu hv
    (Eventually.of_forall fun t => affineFromY_equation B (v t))
    (Eventually.of_forall fun t => affineFromY_equation B (u t))
  simpa only [chartAdd_coe_coe,affineFromY_eq] using h

theorem chartAdd_affine_infty_infty {α : Type*} {l : Filter α}
    (B : ℝ) (hB : B ≠ 0) (u v : α → ℝ)
    (hu : Tendsto (fun t => (u t : OnePoint ℝ)) l (𝓝 ∞))
    (hv : Tendsto (fun t => (v t : OnePoint ℝ)) l (𝓝 ∞)) :
    Tendsto (fun t => chartAdd B hB (u t) (v t)) l (𝓝 ∞) := by
  have h := both_infinity_compact_chart_tendsto B hB
    (fun t => (affineFromY B (u t)).1) u
    (fun t => (affineFromY B (v t)).1) v hu hv
    (Eventually.of_forall fun t => affineFromY_equation B (u t))
    (Eventually.of_forall fun t => affineFromY_equation B (v t))
  simpa only [chartAdd_coe_coe,affineFromY_eq] using h

noncomputable def chartApproach : OnePoint ℝ → Filter ℝ
  | none => coclosedCompact ℝ
  | some y => 𝓝 y

theorem chartApproach_tendsto (p : OnePoint ℝ) :
    Tendsto (fun y : ℝ => (y : OnePoint ℝ)) (chartApproach p) (𝓝 p) := by
  cases p using OnePoint.rec with
  | infty => exact OnePoint.tendsto_coe_infty
  | coe y => exact OnePoint.continuous_coe.continuousAt.tendsto

theorem chartApproach_nhds (p : OnePoint ℝ) :
    𝓝 p = map (fun y : ℝ => (y : OnePoint ℝ)) (chartApproach p) ⊔ pure p := by
  cases p using OnePoint.rec with
  | infty => exact OnePoint.nhds_infty_eq
  | coe y =>
    change 𝓝 (y : OnePoint ℝ) = map (fun t : ℝ => (t : OnePoint ℝ)) (𝓝 y) ⊔ pure (y : OnePoint ℝ)
    rw [← OnePoint.nhds_coe_eq]
    exact (sup_of_le_left (pure_le_nhds _)).symm

theorem chartAdd_approach (B : ℝ) (hB : B ≠ 0) (p q : OnePoint ℝ) :
    Tendsto (fun z : ℝ × ℝ => chartAdd B hB z.1 z.2)
      (chartApproach p ×ˢ chartApproach q) (𝓝 (chartAdd B hB p q)) := by
  cases p using OnePoint.rec with
  | infty =>
    cases q using OnePoint.rec with
    | infty =>
      rw [chartAdd_infty_left]
      exact chartAdd_affine_infty_infty B hB Prod.fst Prod.snd
        (OnePoint.tendsto_coe_infty.comp tendsto_fst)
        (OnePoint.tendsto_coe_infty.comp tendsto_snd)
    | coe b =>
      rw [chartAdd_infty_left]
      have h := chartAdd_affine_finite_infty B hB b Prod.snd Prod.fst
        (show Tendsto Prod.snd (coclosedCompact ℝ ×ˢ 𝓝 b) (𝓝 b) from tendsto_snd)
        (OnePoint.tendsto_coe_infty.comp tendsto_fst)
      simpa only [chartAdd_comm B hB,chartApproach] using h
  | coe a =>
    cases q using OnePoint.rec with
    | infty =>
      rw [chartAdd_infty_right]
      exact chartAdd_affine_finite_infty B hB a Prod.fst Prod.snd
        tendsto_fst (OnePoint.tendsto_coe_infty.comp tendsto_snd)
    | coe b =>
      simpa only [chartApproach,← nhds_prod_eq] using
        (chartAdd_finite_continuous B hB).continuousAt (x := (a,b)) |>.tendsto

set_option maxHeartbeats 1000000 in
theorem chartAdd_continuous (B : ℝ) (hB : B ≠ 0) :
    Continuous (fun z : OnePoint ℝ × OnePoint ℝ => chartAdd B hB z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,q⟩
  change Tendsto _ (𝓝 (p,q)) _
  rw [nhds_prod_eq,chartApproach_nhds p,chartApproach_nhds q,
    sup_prod,prod_sup,prod_sup]
  apply tendsto_sup.mpr
  constructor
  · apply tendsto_sup.mpr
    constructor
    · rw [prod_map_map_eq,tendsto_map'_iff]
      exact chartAdd_approach B hB p q
    · rw [prod_pure,tendsto_map'_iff]
      exact ((chartAdd_right_continuous B hB q).continuousAt.tendsto.comp
        (chartApproach_tendsto p)).comp tendsto_map
  · apply tendsto_sup.mpr
    constructor
    · rw [pure_prod,tendsto_map'_iff]
      exact ((chartAdd_left_continuous B hB p).continuousAt.tendsto.comp
        (chartApproach_tendsto q)).comp tendsto_map
    · rw [prod_pure_pure]
      exact tendsto_pure_nhds _ _

end OldestOpen.Khawwam
