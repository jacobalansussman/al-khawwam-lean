import KhawwamCurveProbe

/-!
The asymmetric split at s=1. The variable t is scaled so that the q-expansion
uses exp(-n*t). The weight-two transformation cancels the Jacobian exactly.
This module depends only on the small solver project and Mathlib.
-/
namespace OldestOpen.Khawwam.Abel
open MeasureTheory Set
noncomputable section

def mode (a : ℕ → ℤ) (n : ℕ) (t : ℝ) : ℂ :=
  (a (n+1) : ℂ) * (Real.exp (-((n+1 : ℕ) : ℝ) * t) : ℂ)

theorem mode_integrable (a : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    IntegrableOn (mode a n) (Ioi x) := by
  have ht := integrableOn_exp_mul_Ioi
    (by exact neg_neg_of_pos (by positivity) : -((n+1:ℕ):ℝ) < 0) x
  exact (Integrable.ofReal ht).const_mul (a (n+1) : ℂ)

theorem exp_integral (n : ℕ) (x : ℝ) :
    (∫ t in Ioi x, Real.exp (-((n+1 : ℕ):ℝ) * t)) =
      Real.exp (-x)^(n+1) / ((n+1:ℕ):ℝ) := by
  have h : -((n+1:ℕ):ℝ) < 0 := neg_neg_of_pos (by positivity)
  rw [integral_exp_mul_Ioi h, neg_div_neg_eq, neg_mul, ← mul_neg, Real.exp_nat_mul]

theorem mode_integral (a : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    (∫ t in Ioi x, mode a n t) = term a (Real.exp (-x)) n := by
  unfold mode term
  rw [integral_const_mul, integral_complex_ofReal, exp_integral]
  push_cast
  <;> ring

theorem mode_norm_integral (a : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    (∫ t in Ioi x, ‖mode a n t‖) = ‖term a (Real.exp (-x)) n‖ := by
  rw [← mode_integral]
  unfold mode
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal,
      exp_integral, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.exp (-x)^(n+1) / ((n+1:ℕ):ℝ))]

theorem upper_integral {a : ℕ → ℤ} {g : ℝ → ℂ} (ha : Growth a)
    (hs : ∀ t : ℝ, 0 < t → HasSum (fun n => mode a n t) (g t))
    {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi x, g t) = F a (Real.exp (-x)) := by
  have hq : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hx
  have hb : Summable (fun n : ℕ => ((n+1:ℕ):ℝ) * Real.exp (-x)^(n+1)) := by
    have h : Summable (fun n : ℕ => (n:ℝ) * Real.exp (-x)^n) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq
    exact (summable_nat_add_iff 1).2 h
  have ht : Summable (fun n : ℕ => ∫ t in Ioi x, ‖mode a n t‖) := by
    simp_rw [mode_norm_integral]
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (term_bound ha (Real.exp_pos _).le) hb
  calc
    _ = ∫ t in Ioi x, ∑' n, mode a n t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact (hs t (hx.trans ht)).tsum_eq.symm
    _ = ∑' n, ∫ t in Ioi x, mode a n t :=
      (integral_tsum_of_summable_integral_norm (F := mode a)
        (μ := volume.restrict (Ioi x)) (fun n => mode_integrable a n x) ht).symm
    _ = _ := by simp only [F, mode_integral]

theorem inversion_image {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (fun t => c / t) '' Ioi (c/x) = Ioo 0 x := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : 0 < t := (div_pos hc hx).trans ht
    refine ⟨div_pos hc ht', (div_lt_iff₀ ht').mpr ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ hx).mp ht
  · intro hy
    have hy' : 0 < y := hy.1
    refine ⟨c/y, ?_, ?_⟩
    · exact div_lt_div_of_pos_left hc hy' hy.2
    · change c / (c/y) = y
      field_simp

theorem lower_integral {g : ℝ → ℂ} {c x : ℝ} {w : ℂ}
    (hc : 0 < c) (hx : 0 < x)
    (hinv : ∀ t : ℝ, 0 < t → (c/t^2) • g (c/t) = w * g t) :
    (∫ y in Ioo 0 x, g y) = w * ∫ t in Ioi (c/x), g t := by
  have hp : ∀ t ∈ Ioi (c/x), 0 < t := fun _ ht => (div_pos hc hx).trans ht
  have hd : ∀ t ∈ Ioi (c/x),
      HasDerivWithinAt (fun u => c/u) (-c/t^2) (Ioi (c/x)) t := by
    intro t ht
    have h := (hasDerivAt_const t c).fun_div (hasDerivAt_id' t) (hp t ht).ne'
    simpa using h.hasDerivWithinAt (s := Ioi (c/x))
  have hi : InjOn (fun t => c/t) (Ioi (c/x)) := by
    intro s hs t ht he
    have he' : c*t = c*s := (div_eq_div_iff (hp s hs).ne' (hp t ht).ne').mp he
    exact (mul_left_cancel₀ hc.ne' he').symm
  rw [← inversion_image hc hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi g,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : 0 ≤ c/t^2 := div_nonneg hc.le (sq_nonneg _)
  change |-c / t^2| • g (c/t) = w * g t
  rw [neg_div, abs_neg, abs_of_nonneg h]
  exact hinv t (hp t ht)

def invScale (N : ℕ) : ℝ := 4 * Real.pi^2 / (N:ℝ)

theorem split_of_ray {a : ℕ → ℤ} {g : ℝ → ℂ} {N D : ℕ} {w : ℂ} {z : ℂ}
    (ha : Growth a) (hN : 0<N) (hD : N ≤ D) (hw : ‖w‖ ≤ 1)
    (hi : IntegrableOn g (Ioi 0))
    (he : z = ∫ t in Ioi (0:ℝ), g t)
    (hs : ∀ t : ℝ, 0 < t → HasSum (fun n => mode a n t) (g t))
    (hinv : ∀ t : ℝ, 0 < t →
      (invScale N/t^2) • g (invScale N/t) = w * g t) :
    Split a D z := by
  have hc : 0 < invScale N := by unfold invScale; positivity
  refine ⟨N,hN,hD,w,hw,?_⟩
  intro x hx
  have hi' : IntegrableOn g (Ioc 0 x ∪ Ioi x) := by
    rw [Ioc_union_Ioi_eq_Ioi hx.le]
    exact hi
  have hd : Disjoint (Ioc (0:ℝ) x) (Ioi x) :=
    Set.disjoint_left.mpr fun _ ht hu => (not_lt.mpr ht.2) hu
  have hd' : Real.exp (-(invScale N / x)) = dual N x := by
    unfold invScale dual
    simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
  rw [he, ← Ioc_union_Ioi_eq_Ioi hx.le,
      setIntegral_union hd measurableSet_Ioi hi'.left_of_union hi'.right_of_union,
      integral_Ioc_eq_integral_Ioo, lower_integral hc hx hinv,
      upper_integral ha hs (div_pos hc hx), upper_integral ha hs hx, hd', add_comm]

end
end OldestOpen.Khawwam.Abel
