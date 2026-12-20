import OldestOpen.Khawwam.OppositeLimits

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

/-- Cancellation-free chord formulas with the finite summand first. -/
theorem finite_infinity_chord (B a b x y : ℝ) (hd : x - a ≠ 0)
    (he : y ^ 2 = x ^ 3 + B) (hb : b ^ 2 = a ^ 3 + B) :
    secantCoordinates B ((a,b),(x,y)) =
      ((a*x^2+a^2*x-2*b*y+2*B)/(x-a)^2,
       (b*x^3+3*a*b*x^2-3*a^2*x*y-(a^3+4*B)*y+4*B*b)/(x-a)^3) := by
  have hl : (b-y)/(a-x) = (y-b)/(x-a) := by
    rw [show b-y = -(y-b) by ring, show a-x = -(x-a) by ring, neg_div_neg_eq]
  have hX : ((y-b)/(x-a))^2-a-x = (a*x^2+a^2*x-2*b*y+2*B)/(x-a)^2 := by
    apply (eq_div_iff (pow_ne_zero _ hd)).mpr
    field_simp [hd]
    linear_combination he + hb
  apply Prod.ext
  · simp only [secantCoordinates, realShortCurve, WeierstrassCurve.Affine.addX,
      zero_mul, add_zero, sub_zero]
    rw [hl]
    exact hX
  · simp only [secantCoordinates, realShortCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero]
    rw [hl, hX]
    apply (eq_div_iff (pow_ne_zero _ hd)).mpr
    field_simp [hd]
    linear_combination 2*b*he - 2*y*hb

theorem mordell_scaled_y_square (B x y : ℝ) (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + B) : (y / x ^ 2) ^ 2 = x⁻¹ + B * (x⁻¹) ^ 4 := by
  field_simp [hx]
  linear_combination he

theorem mordell_scaled_y_tendsto_zero {α : Type*} {l : Filter α}
    (B : ℝ) (x y : α → ℝ) (hx : Tendsto x l atTop)
    (he : ∀ᶠ a in l, y a ^ 2 = x a ^ 3 + B) :
    Tendsto (fun a => y a / x a ^ 2) l (𝓝 0) := by
  have hi : Tendsto (fun a => (x a)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have hs : Tendsto (fun a => (y a / x a ^ 2) ^ 2) l (𝓝 0) := by
    have ht := hi.add ((tendsto_const_nhds (x := B)).mul (hi.pow 4))
    have ht' : Tendsto (fun a => (x a)⁻¹ + B * ((x a)⁻¹)^4) l (𝓝 0) := by simpa using ht
    apply ht'.congr'
    filter_upwards [he, hx.eventually_gt_atTop 0] with a ha hxpos
    exact (mordell_scaled_y_square B _ _ (ne_of_gt hxpos) ha).symm
  have ha := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have habs : Tendsto (fun a => |y a / x a ^ 2|) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using ha
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

noncomputable def scaledInfinitySum (B : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  let a := q.1.1; let b := q.1.2; let u := q.2.1; let v := q.2.2
  ((a+a^2*u-2*b*v+2*B*u^2)/(1-a*u)^2,
   (b+3*a*b*u-3*a^2*v-(a^3+4*B)*v*u+4*B*b*u^3)/(1-a*u)^3)

theorem finite_infinity_chord_scaled (B a b x y : ℝ) (hx : x ≠ 0) (hd : x-a ≠ 0)
    (he : y ^ 2 = x ^ 3 + B) (hb : b ^ 2 = a ^ 3 + B) :
    secantCoordinates B ((a,b),(x,y)) = scaledInfinitySum B ((a,b),(x⁻¹,y/x^2)) := by
  rw [finite_infinity_chord B a b x y hd he hb]
  simp only [scaledInfinitySum]
  have hden : 1-a*x⁻¹ = (x-a)/x := by field_simp
  rw [hden]
  apply Prod.ext <;> dsimp <;> field_simp [hx,hd]

theorem scaledInfinitySum_at_zero (B a b : ℝ) :
    scaledInfinitySum B ((a,b),(0,0)) = (a,b) := by simp [scaledInfinitySum]

theorem scaledInfinitySum_continuousAt (B a b : ℝ) :
    ContinuousAt (scaledInfinitySum B) ((a,b),(0,0)) := by
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((a,b),(0,0))
  have ha : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) z :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hb : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) z :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hu : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) z :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hv : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) z :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hd : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => 1-q.1.1*q.2.1) z :=
    continuousAt_const.sub (ha.mul hu)
  have hnx : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      q.1.1+q.1.1^2*q.2.1-2*q.1.2*q.2.2+2*B*q.2.1^2) z :=
    ((ha.add ((ha.pow 2).mul hu)).sub ((continuousAt_const.mul hb).mul hv)).add
      (continuousAt_const.mul (hu.pow 2))
  have hny : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      q.1.2+3*q.1.1*q.1.2*q.2.1-3*q.1.1^2*q.2.2-
        (q.1.1^3+4*B)*q.2.2*q.2.1+4*B*q.1.2*q.2.1^3) z :=
    (((hb.add (((continuousAt_const.mul ha).mul hb).mul hu)).sub
      ((continuousAt_const.mul (ha.pow 2)).mul hv)).sub
        ((((ha.pow 3).add continuousAt_const).mul hv).mul hu)).add
          ((continuousAt_const.mul hb).mul (hu.pow 3))
  exact (hnx.div (hd.pow 2) (by simp [z])).prodMk
    (hny.div (hd.pow 3) (by simp [z]))

theorem finite_infinity_secant_tendsto {α : Type*} {l : Filter α}
    (B a₀ b₀ : ℝ) (a b x y : α → ℝ)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hx : Tendsto x l atTop)
    (he : ∀ᶠ t in l, y t ^ 2 = x t ^ 3 + B)
    (hf : ∀ᶠ t in l, b t ^ 2 = a t ^ 3 + B) :
    Tendsto (fun t => secantCoordinates B ((a t,b t),(x t,y t))) l (𝓝 (a₀,b₀)) := by
  have hi : Tendsto (fun t => (x t)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have hv := mordell_scaled_y_tendsto_zero B x y hx he
  have hp : Tendsto (fun t => ((a t,b t),((x t)⁻¹,y t/x t^2))) l
      (𝓝 ((a₀,b₀),(0,0))) := (ha.prodMk_nhds hb).prodMk_nhds (hi.prodMk_nhds hv)
  have ht := (scaledInfinitySum_continuousAt B a₀ b₀).tendsto.comp hp
  rw [scaledInfinitySum_at_zero] at ht
  apply ht.congr'
  filter_upwards [he,hf,hx.eventually_gt_atTop 0,hx.eventually_ge_atTop (a₀+2),
    ha.eventually (gt_mem_nhds (show a₀ < a₀+1 by linarith))] with t he hf hx0 hxlarge ha
  exact (finite_infinity_chord_scaled B _ _ _ _ (ne_of_gt hx0)
    (by linarith) he hf).symm

theorem finite_infinity_compactSumY_tendsto {α : Type*} {l : Filter α}
    (B a₀ b₀ : ℝ) (a b x y : α → ℝ)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hx : Tendsto x l atTop)
    (he : ∀ᶠ t in l, y t ^ 2 = x t ^ 3 + B)
    (hf : ∀ᶠ t in l, b t ^ 2 = a t ^ 3 + B) :
    Tendsto (fun t => compactSumY B ((a t,b t),(x t,y t))) l (𝓝 (b₀ : OnePoint ℝ)) := by
  have ht := finite_infinity_secant_tendsto B a₀ b₀ a b x y ha hb hx he hf
  have hty : Tendsto (fun t => ((secantCoordinates B ((a t,b t),(x t,y t))).2 : OnePoint ℝ))
      l (𝓝 (b₀ : OnePoint ℝ)) :=
    (OnePoint.continuous_coe.comp continuous_snd).continuousAt.tendsto.comp ht
  apply hty.congr'
  filter_upwards [hx.eventually_ge_atTop (a₀+2),
    ha.eventually (gt_mem_nhds (show a₀ < a₀+1 by linarith))] with t hxlarge ha
  have hne : a t ≠ x t := by linarith
  have hn : ¬ IsVerticalPair B ((a t,b t),(x t,y t)) := fun h => hne h.1
  simp only [compactSumY, ite_eq_right hn]
  rw [secantCoordinates_eq_library_slope B _ hne]
  rfl

theorem mordell_x_tendsto_atTop_of_abs_y {α : Type*} {l : Filter α}
    (B : ℝ) (x y : α → ℝ) (hy : Tendsto (fun t => |y t|) l atTop)
    (he : ∀ᶠ t in l, y t ^ 2 = x t ^ 3 + B) : Tendsto x l atTop := by
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [he,hy.eventually_ge_atTop (|M^3+B|+2)] with t he hy
  by_contra! hx
  have hc : x t ^ 3 ≤ M ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hx.le
  have hya : 1 ≤ |y t| := by linarith [abs_nonneg (M^3+B)]
  have hm := mul_nonneg (abs_nonneg (y t)) (sub_nonneg.mpr hya)
  nlinarith [sq_abs (y t),le_abs_self (M^3+B)]

theorem secant_equation (B a b x y : ℝ) (hx : a ≠ x)
    (ha : b^2=a^3+B) (he : y^2=x^3+B) :
    (secantCoordinates B ((a,b),(x,y))).2^2 =
      (secantCoordinates B ((a,b),(x,y))).1^3+B := by
  have h := (realShortCurve B).equation_add
    ((realShortCurve_equation B _ _).mpr ha) ((realShortCurve_equation B _ _).mpr he)
    (fun h => hx h.1)
  rw [secantCoordinates_eq_library_slope B _ hx]
  exact (realShortCurve_equation B _ _).mp h

theorem secant_point_eq_add (B a b x y : ℝ) (hx : a ≠ x)
    (ha : (realShortCurve B).Nonsingular a b) (he : (realShortCurve B).Nonsingular x y) :
    ∃ hS : (realShortCurve B).Nonsingular
        (secantCoordinates B ((a,b),(x,y))).1 (secantCoordinates B ((a,b),(x,y))).2,
      WeierstrassCurve.Affine.Point.some _ _ hS =
        WeierstrassCurve.Affine.Point.some a b ha + .some x y he := by
  rw [secantCoordinates_eq_library_slope B _ hx]
  exact ⟨(realShortCurve B).nonsingular_add ha he (fun h => hx h.1),
    (WeierstrassCurve.Affine.Point.add_some (fun h => hx h.1)).symm⟩

/-- Exact cancellation in the real group, linked to the concrete sum chart. -/
theorem compactSumY_translation_cancel (B r s x₁ y₁ x₂ y₂ : ℝ) (hB : B ≠ 0)
    (hr : s^2=r^3+B) (h₁ : y₁^2=x₁^3+B) (h₂ : y₂^2=x₂^3+B)
    (hx₁ : r ≠ x₁) (hx₂ : r ≠ x₂) :
    compactSumY B (secantCoordinates B ((r,s),(x₁,y₁)),
      secantCoordinates B ((r,-s),(x₂,y₂))) = compactSumY B ((x₁,y₁),(x₂,y₂)) := by
  let := realShortCurve_isElliptic B hB
  have hR := (realShortCurve B).equation_iff_nonsingular.mp ((realShortCurve_equation B _ _).mpr hr)
  have hNR := (realShortCurve B).equation_iff_nonsingular.mp
    ((realShortCurve_equation B r (-s)).mpr (by simpa only [neg_sq] using hr))
  have hP := (realShortCurve B).equation_iff_nonsingular.mp ((realShortCurve_equation B _ _).mpr h₁)
  have hQ := (realShortCurve B).equation_iff_nonsingular.mp ((realShortCurve_equation B _ _).mpr h₂)
  obtain ⟨hF,hFe⟩ := secant_point_eq_add B r s x₁ y₁ hx₁ hR hP
  obtain ⟨hG,hGe⟩ := secant_point_eq_add B r (-s) x₂ y₂ hx₂ hNR hQ
  have hneg : WeierstrassCurve.Affine.Point.some r (-s) hNR =
      -(WeierstrassCurve.Affine.Point.some r s hR) := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [realShortCurve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
  rw [hneg] at hGe
  have hassoc : WeierstrassCurve.Affine.Point.some _ _ hF + .some _ _ hG =
      WeierstrassCurve.Affine.Point.some x₁ y₁ hP + .some x₂ y₂ hQ := by
    rw [hFe,hGe]
    abel
  have hh := congrArg (realPointYChart B) hassoc
  rw [realPointYChart_add_some,realPointYChart_add_some] at hh
  exact hh

/-- Both affine inputs tend to infinity. Exact output vertical branches are
included through the opposite-pair theorem and actual group associativity. -/
theorem both_infinity_compactSumY_tendsto {α : Type*} {l : Filter α}
    (B : ℝ) (hB : B ≠ 0) (x₁ y₁ x₂ y₂ : α → ℝ)
    (hx₁ : Tendsto x₁ l atTop) (hx₂ : Tendsto x₂ l atTop)
    (he₁ : ∀ᶠ t in l, y₁ t^2=x₁ t^3+B) (he₂ : ∀ᶠ t in l, y₂ t^2=x₂ t^3+B) :
    Tendsto (fun t => compactSumY B ((x₁ t,y₁ t),(x₂ t,y₂ t))) l (𝓝 ∞) := by
  obtain ⟨r,hr⟩ := real_cube_surjective (1-B)
  have hR : (1:ℝ)^2 = r^3+B := by linarith
  have hNR : (-1:ℝ)^2 = r^3+B := by nlinarith
  let F := fun t => secantCoordinates B ((r,1),(x₁ t,y₁ t))
  let G := fun t => secantCoordinates B ((r,-1),(x₂ t,y₂ t))
  have hF : Tendsto F l (𝓝 (r,1)) := finite_infinity_secant_tendsto B r 1
    (fun _ => r) (fun _ => 1) x₁ y₁ tendsto_const_nhds tendsto_const_nhds hx₁ he₁
      (Eventually.of_forall fun _ => hR)
  have hG : Tendsto G l (𝓝 (r,-1)) := finite_infinity_secant_tendsto B r (-1)
    (fun _ => r) (fun _ => -1) x₂ y₂ tendsto_const_nhds tendsto_const_nhds hx₂ he₂
      (Eventually.of_forall fun _ => hNR)
  have hn₁ : ∀ᶠ t in l, r ≠ x₁ t := (hx₁.eventually_gt_atTop r).mono fun _ h => ne_of_lt h
  have hn₂ : ∀ᶠ t in l, r ≠ x₂ t := (hx₂.eventually_gt_atTop r).mono fun _ h => ne_of_lt h
  have hEF : ∀ᶠ t in l, (F t).2^2=(F t).1^3+B := by
    filter_upwards [he₁,hn₁] with t he hn
    exact secant_equation B r 1 _ _ hn hR he
  have hEG : ∀ᶠ t in l, (G t).2^2=(G t).1^3+B := by
    filter_upwards [he₂,hn₂] with t he hn
    exact secant_equation B r (-1) _ _ hn hNR he
  have ht := opposite_compactSumY_tendsto B r 1 (by norm_num) (fun t => (F t,G t))
    (hF.prodMk_nhds hG) hEF hEG
  apply ht.congr'
  filter_upwards [he₁,he₂,hn₁,hn₂] with t h₁ h₂ hn₁ hn₂
  exact compactSumY_translation_cancel B r 1 _ _ _ _ hB hR h₁ h₂ hn₁ hn₂

theorem mordell_x_tendsto_of_compactY_infty {α : Type*} {l : Filter α}
    (B : ℝ) (x y : α → ℝ)
    (hy : Tendsto (fun t => (y t : OnePoint ℝ)) l (𝓝 ∞))
    (he : ∀ᶠ t in l, y t^2=x t^3+B) : Tendsto x l atTop := by
  have hc : Tendsto y l (coclosedCompact ℝ) := by
    rw [← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.mpr hy
  have hb : Tendsto y l (Bornology.cobounded ℝ) := by
    simpa only [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact] using hc
  have hn := tendsto_norm_atTop_iff_cobounded.mpr hb
  exact mordell_x_tendsto_atTop_of_abs_y B x y
    (by simpa only [Real.norm_eq_abs] using hn) he

theorem finite_infinity_compact_chart_tendsto {α : Type*} {l : Filter α}
    (B a₀ b₀ : ℝ) (a b x y : α → ℝ)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hy : Tendsto (fun t => (y t : OnePoint ℝ)) l (𝓝 ∞))
    (he : ∀ᶠ t in l, y t^2=x t^3+B) (hf : ∀ᶠ t in l, b t^2=a t^3+B) :
    Tendsto (fun t => compactSumY B ((a t,b t),(x t,y t))) l (𝓝 (b₀ : OnePoint ℝ)) :=
  finite_infinity_compactSumY_tendsto B a₀ b₀ a b x y ha hb
    (mordell_x_tendsto_of_compactY_infty B x y hy he) he hf

theorem both_infinity_compact_chart_tendsto {α : Type*} {l : Filter α}
    (B : ℝ) (hB : B ≠ 0) (x₁ y₁ x₂ y₂ : α → ℝ)
    (hy₁ : Tendsto (fun t => (y₁ t : OnePoint ℝ)) l (𝓝 ∞))
    (hy₂ : Tendsto (fun t => (y₂ t : OnePoint ℝ)) l (𝓝 ∞))
    (he₁ : ∀ᶠ t in l, y₁ t^2=x₁ t^3+B) (he₂ : ∀ᶠ t in l, y₂ t^2=x₂ t^3+B) :
    Tendsto (fun t => compactSumY B ((x₁ t,y₁ t),(x₂ t,y₂ t))) l (𝓝 ∞) :=
  both_infinity_compactSumY_tendsto B hB x₁ y₁ x₂ y₂
    (mordell_x_tendsto_of_compactY_infty B x₁ y₁ hy₁ he₁)
    (mordell_x_tendsto_of_compactY_infty B x₂ y₂ hy₂ he₂) he₁ he₂

end OldestOpen.Khawwam



