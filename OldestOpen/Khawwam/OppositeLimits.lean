import OldestOpen.Khawwam.LocalContinuity

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

/-- Far out on a real Mordell curve, the absolute y-coordinate dominates x. -/
theorem mordell_abs_y_ge_x (B x y : ℝ) (he : y ^ 2 = x ^ 3 + B)
    (hx : max 2 |B| ≤ x) : x ≤ |y| := by
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hB : -x ≤ B := le_trans (neg_le_neg ((le_max_right _ _).trans hx)) (neg_abs_le B)
  by_contra! h
  have hc := mul_nonneg (sub_nonneg.mpr hx2)
    (show 0 ≤ x ^ 2 + x by nlinarith [sq_nonneg x])
  have hs := mul_pos (sub_pos.mpr h) (show 0 < x + |y| by positivity)
  nlinarith [sq_abs y]

theorem mordell_abs_y_tendsto_atTop {α : Type*} {l : Filter α} (B : ℝ)
    (x y : α → ℝ) (hx : Tendsto x l atTop)
    (he : ∀ᶠ a in l, y a ^ 2 = x a ^ 3 + B) :
    Tendsto (fun a => |y a|) l atTop := by
  apply tendsto_atTop_mono' l ?_ hx
  filter_upwards [he, hx.eventually_ge_atTop (max 2 |B|)] with a ha hb
  exact mordell_abs_y_ge_x B (x a) (y a) ha hb

theorem onePoint_y_tendsto_infty_of_abs {α : Type*} {l : Filter α} (y : α → ℝ)
    (hy : Tendsto (fun a => |y a|) l atTop) :
    Tendsto (fun a => (y a : OnePoint ℝ)) l (𝓝 ∞) := by
  have hc : Tendsto y l (coclosedCompact ℝ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp (by simpa only [Real.norm_eq_abs] using hy)
  exact OnePoint.tendsto_coe_infty.comp hc

/-- Generic nonzero-over-vanishing denominator escape, with the denominator
explicitly nonzero eventually. -/
theorem norm_div_tendsto_atTop {α : Type*} {l : Filter α}
    (f g : α → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hf : Tendsto f l (𝓝 c)) (hg : Tendsto g l (𝓝 0))
    (hne : ∀ᶠ a in l, g a ≠ 0) :
    Tendsto (fun a => ‖f a / g a‖) l atTop := by
  have hgn : Tendsto g l (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hg, hne⟩
  have hi := tendsto_norm_inv_nhdsNE_zero_atTop.comp hgn
  have hm := hf.norm.pos_mul_atTop (norm_pos_iff.mpr hc) hi
  simpa only [div_eq_mul_inv, norm_mul, Function.comp_def] using hm

/-- Opposite-pair escape for the punctured secant branch. This does not yet
combine approaches lying exactly on the vertical branch. -/
theorem opposite_secant_x_tendsto {α : Type*} {l : Filter α}
    (B x y : ℝ) (hy : y ≠ 0) (p : α → (ℝ × ℝ) × (ℝ × ℝ))
    (hp : Tendsto p l (𝓝 ((x,y),(x,-y))))
    (hne : ∀ᶠ a in l, (p a).1.1 ≠ (p a).2.1) :
    Tendsto (fun a => (secantCoordinates B (p a)).1) l atTop := by
  have hn : Tendsto (fun a => (p a).1.2 - (p a).2.2) l (𝓝 (y - -y)) :=
    (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2 - q.2.2) by
      fun_prop).continuousAt.tendsto.comp hp
  have hd : Tendsto (fun a => (p a).1.1 - (p a).2.1) l (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 - q.2.1) by
      fun_prop).continuousAt.tendsto.comp hp
  have hs := norm_div_tendsto_atTop _ _ (y - -y) (by intro h; apply hy; linarith) hn hd
    (hne.mono fun a ha => sub_ne_zero.mpr ha)
  have hs2 : Tendsto (fun a => ((p a).1.2 - (p a).2.2) ^ 2 /
      ((p a).1.1 - (p a).2.1) ^ 2) l atTop := by
    have hh := (tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp hs
    simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs, div_pow] using hh
  have hx : Tendsto (fun a => (p a).1.1 + (p a).2.1) l (𝓝 (x+x)) :=
    (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 + q.2.1) by
      fun_prop).continuousAt.tendsto.comp hp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hs2.eventually_ge_atTop (b + (x+x+1)),
    hx.eventually (gt_mem_nhds (show x+x < x+x+1 by linarith))] with a ha hb
  simp only [secantCoordinates, realShortCurve, WeierstrassCurve.Affine.addX,
    zero_mul, add_zero, sub_zero, div_pow]
  linarith

theorem opposite_secant_y_tendsto {α : Type*} {l : Filter α}
    (B x y : ℝ) (hy : y ≠ 0) (p : α → (ℝ × ℝ) × (ℝ × ℝ))
    (hp : Tendsto p l (𝓝 ((x,y),(x,-y))))
    (hne : ∀ᶠ a in l, (p a).1.1 ≠ (p a).2.1)
    (he₁ : ∀ᶠ a in l, (p a).1.2 ^ 2 = (p a).1.1 ^ 3 + B)
    (he₂ : ∀ᶠ a in l, (p a).2.2 ^ 2 = (p a).2.1 ^ 3 + B) :
    Tendsto (fun a => ((secantCoordinates B (p a)).2 : OnePoint ℝ)) l (𝓝 ∞) := by
  have hx := opposite_secant_x_tendsto B x y hy p hp hne
  have he : ∀ᶠ a in l, (secantCoordinates B (p a)).2 ^ 2 =
      (secantCoordinates B (p a)).1 ^ 3 + B := by
    filter_upwards [he₁, he₂, hne] with a h₁ h₂ hxy
    have hsum := (realShortCurve B).equation_add
      ((realShortCurve_equation B _ _).mpr h₁)
      ((realShortCurve_equation B _ _).mpr h₂) (fun h => hxy h.1)
    rw [secantCoordinates_eq_library_slope B (p a) hxy]
    exact (realShortCurve_equation B _ _).mp hsum
  exact onePoint_y_tendsto_infty_of_abs _
    (mordell_abs_y_tendsto_atTop B _ _ hx he)

def IsVerticalPair (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  p.1.1 = p.2.1 ∧ p.1.2 = (realShortCurve B).negY p.2.1 p.2.2

noncomputable def compactSumY (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : OnePoint ℝ := by
  classical
  exact if IsVerticalPair B p then ∞ else (librarySumCoordinates B p).2

noncomputable def realPointYChart (B : ℝ) : (realShortCurve B).Point → OnePoint ℝ
  | .zero => ∞
  | .some _ y _ => y

theorem realPointYChart_add_some (B x₁ x₂ y₁ y₂ : ℝ)
    (h₁ : (realShortCurve B).Nonsingular x₁ y₁)
    (h₂ : (realShortCurve B).Nonsingular x₂ y₂) :
    realPointYChart B (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) =
      compactSumY B ((x₁,y₁),(x₂,y₂)) := by
  classical
  unfold compactSumY
  by_cases hv : IsVerticalPair B ((x₁,y₁),(x₂,y₂))
  · rw [ite_eq_left hv, WeierstrassCurve.Affine.Point.add_of_Y_eq hv.1 hv.2]
    rfl
  · rw [ite_eq_right hv, WeierstrassCurve.Affine.Point.add_some hv]
    rfl

/-- Full opposite-pair coordinate limit, allowing arbitrary visits to the exact
vertical branch. Its agreement with actual point addition is proved above. -/
theorem opposite_compactSumY_tendsto {α : Type*} {l : Filter α}
    (B x y : ℝ) (hy : y ≠ 0) (p : α → (ℝ × ℝ) × (ℝ × ℝ))
    (hp : Tendsto p l (𝓝 ((x,y),(x,-y))))
    (he₁ : ∀ᶠ a in l, (p a).1.2 ^ 2 = (p a).1.1 ^ 3 + B)
    (he₂ : ∀ᶠ a in l, (p a).2.2 ^ 2 = (p a).2.1 ^ 3 + B) :
    Tendsto (fun a => compactSumY B (p a)) l (𝓝 ∞) := by
  classical
  unfold compactSumY
  apply Filter.Tendsto.if tendsto_const_nhds
  let l' := l ⊓ 𝓟 {a | ¬ IsVerticalPair B (p a)}
  have hn : ∀ᶠ a in l', ¬ IsVerticalPair B (p a) :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hd : ∀ᶠ a in l, (p a).1.2 ≠ (p a).2.2 := by
    have ht : Tendsto (fun a => (p a).1.2 - (p a).2.2) l (𝓝 (y - -y)) :=
      (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2 - q.2.2) by
        fun_prop).continuousAt.tendsto.comp hp
    exact (ht.eventually (eventually_ne_nhds (show y - -y ≠ 0 by
      intro h; apply hy; linarith))).mono fun a ha => sub_ne_zero.mp ha
  have hx : ∀ᶠ a in l', (p a).1.1 ≠ (p a).2.1 := by
    filter_upwards [hn, he₁.filter_mono inf_le_left, he₂.filter_mono inf_le_left,
      hd.filter_mono inf_le_left] with a hnv h₁ h₂ hdiff
    intro hxe
    apply hnv
    refine ⟨hxe, ?_⟩
    have hh : ((p a).1.2 - (p a).2.2) * ((p a).1.2 + (p a).2.2) = 0 := by
      rw [hxe] at h₁
      nlinarith [h₁,h₂]
    have hh' := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hdiff)
    simp only [realShortCurve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    linarith
  have ht := opposite_secant_y_tendsto B x y hy p (hp.mono_left inf_le_left) hx
    (he₁.filter_mono inf_le_left) (he₂.filter_mono inf_le_left)
  apply ht.congr'
  filter_upwards [hx] with a hxa
  rw [secantCoordinates_eq_library_slope B (p a) hxa]
  rfl

theorem realPointYChart_eq_compactChart (B : ℝ) (hB : B ≠ 0)
    (P : (realShortCurve B).Point) :
    realPointYChart B P = compactRealLocusHomeomorph B (realPointCompactEquiv B hB P) := by
  cases P <;> rfl

theorem nonvertical_y_sum_ne_zero (B x₁ x₂ y₁ y₂ : ℝ)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + B)
    (hn : ¬ IsVerticalPair B ((x₁,y₁),(x₂,y₂))) : y₁ + y₂ ≠ 0 := by
  intro h
  apply hn
  have hye : y₂ = -y₁ := by linarith
  have hx3 : x₁ ^ 3 = x₂ ^ 3 := by
    rw [hye] at h₂
    nlinarith [h₁,h₂]
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective hx3, ?_⟩
  simp only [realShortCurve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
  linarith

/-- Escape in the nonvertical branch near a nonsingular order-two point. -/
theorem orderTwo_regularized_x_tendsto {α : Type*} {l : Filter α}
    (B x : ℝ) (hx : x ≠ 0) (p : α → (ℝ × ℝ) × (ℝ × ℝ))
    (hp : Tendsto p l (𝓝 ((x,0),(x,0))))
    (hne : ∀ᶠ a in l, (p a).1.2 + (p a).2.2 ≠ 0) :
    Tendsto (fun a => (regularizedSum B (p a)).1) l atTop := by
  have hc : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      q.1.1 ^ 2 + q.1.1*q.2.1 + q.2.1 ^ 2) := by fun_prop
  have hca : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      q.1.1 ^ 2 + q.1.1*q.2.1 + q.2.1 ^ 2) ((x,0),(x,0)) := hc.continuousAt
  have hn : Tendsto (fun a => (p a).1.1 ^ 2 + (p a).1.1 * (p a).2.1 + (p a).2.1 ^ 2)
      l (𝓝 (x ^ 2 + x*x + x ^ 2)) := hca.tendsto.comp hp
  have hd : Tendsto (fun a => (p a).1.2 + (p a).2.2) l (𝓝 0) := by
    simpa only [Function.comp_def, zero_add] using
      (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2 + q.2.2) by
        fun_prop).continuousAt.tendsto.comp hp
  have hs := norm_div_tendsto_atTop _ _ (x ^ 2 + x*x + x ^ 2)
    (by nlinarith [sq_pos_of_ne_zero hx]) hn hd hne
  have hs2 : Tendsto (fun a => (regularizedSlope (p a)) ^ 2) l atTop := by
    have hh := (tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp hs
    simpa only [Function.comp_def, regularizedSlope, Real.norm_eq_abs, sq_abs] using hh
  have hxs : Tendsto (fun a => (p a).1.1 + (p a).2.1) l (𝓝 (x+x)) :=
    (show Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 + q.2.1) by
      fun_prop).continuousAt.tendsto.comp hp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hs2.eventually_ge_atTop (b + (x+x+1)),
    hxs.eventually (gt_mem_nhds (show x+x < x+x+1 by linarith))] with a ha hb
  simp only [regularizedSum, realShortCurve, WeierstrassCurve.Affine.addX,
    zero_mul, add_zero, sub_zero]
  linarith

/-- Full order-two limit, including arbitrary exact vertical-branch visits. -/
theorem orderTwo_compactSumY_tendsto {α : Type*} {l : Filter α}
    (B x : ℝ) (hx : x ≠ 0) (p : α → (ℝ × ℝ) × (ℝ × ℝ))
    (hp : Tendsto p l (𝓝 ((x,0),(x,0))))
    (he₁ : ∀ᶠ a in l, (p a).1.2 ^ 2 = (p a).1.1 ^ 3 + B)
    (he₂ : ∀ᶠ a in l, (p a).2.2 ^ 2 = (p a).2.1 ^ 3 + B) :
    Tendsto (fun a => compactSumY B (p a)) l (𝓝 ∞) := by
  classical
  unfold compactSumY
  apply Filter.Tendsto.if tendsto_const_nhds
  let l' := l ⊓ 𝓟 {a | ¬ IsVerticalPair B (p a)}
  have hn : ∀ᶠ a in l', ¬ IsVerticalPair B (p a) :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hys : ∀ᶠ a in l', (p a).1.2 + (p a).2.2 ≠ 0 := by
    filter_upwards [hn, he₁.filter_mono inf_le_left, he₂.filter_mono inf_le_left] with a hn h₁ h₂
    exact nonvertical_y_sum_ne_zero B _ _ _ _ h₁ h₂ hn
  have hxlim := orderTwo_regularized_x_tendsto B x hx p (hp.mono_left inf_le_left) hys
  have he : ∀ᶠ a in l', (regularizedSum B (p a)).2 ^ 2 =
      (regularizedSum B (p a)).1 ^ 3 + B := by
    filter_upwards [hn, hys, he₁.filter_mono inf_le_left, he₂.filter_mono inf_le_left]
      with a hn hys h₁ h₂
    have hsum := (realShortCurve B).equation_add
      ((realShortCurve_equation B _ _).mpr h₁)
      ((realShortCurve_equation B _ _).mpr h₂) hn
    rw [regularizedSum_eq_library B (p a) h₁ h₂ hys]
    exact (realShortCurve_equation B _ _).mp hsum
  have ht := onePoint_y_tendsto_infty_of_abs _ (mordell_abs_y_tendsto_atTop B _ _ hxlim he)
  apply ht.congr'
  filter_upwards [hys, he₁.filter_mono inf_le_left, he₂.filter_mono inf_le_left] with a hys h₁ h₂
  rw [regularizedSum_eq_library B (p a) h₁ h₂ hys]
  rfl

end OldestOpen.Khawwam



