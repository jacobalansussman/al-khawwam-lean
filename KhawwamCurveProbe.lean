import KhawwamAbel

namespace OldestOpen.Khawwam.Abel

/-- A finite sum of rationals, with no numerical oracles. -/
def prefixQ (a : ℕ → ℤ) (q : ℚ) (K : ℕ) : ℚ :=
  ∑ n ∈ Finset.range K, (a (n+1) : ℚ) / ((n+1:ℕ) : ℚ) * q^(n+1)

def lengthAt (D k : ℕ) : ℕ :=
  geometricCutoff (scale D k : ℚ) (ratio (scale D k))
    (by exact_mod_cast scale_pos D k) (ratio_lt _) k

def center (a : ℕ → ℤ) (D k : ℕ) : ℚ :=
  prefixQ a (ratio (scale D k)^2) (lengthAt D k)

def radius (k : ℕ) : ℚ := 2 * geometricEps k

def interval (B : ℤ) (D k : ℕ) : ℚ × ℚ :=
  let c := center (coeff B) D k
  (c - radius k, c + radius k)

def test (B : ℤ) (D k : ℕ) : Bool :=
  rectangleHit (center (coeff B) D k) 0 (radius k)

theorem prefix_cast (a : ℕ → ℤ) (m K : ℕ) :
    ∑ n ∈ Finset.range K, term a ((ratio m:ℝ)^2) n =
      ((prefixQ a (ratio m^2) K : ℝ) : ℂ) := by
  unfold prefixQ term
  push_cast
  <;> rfl

theorem main_error {a : ℕ → ℤ} (ha : Growth a) (D k : ℕ) :
    ‖F a (Real.exp (-splitAt (scale D k))) - ((center a D k : ℝ) : ℂ)‖ ≤
      (geometricEps k : ℝ) := by
  rw [exp_splitAt (scale_pos D k)]
  let m := scale D k
  have hm : 0 < (m:ℚ) := by exact_mod_cast scale_pos D k
  have hr : ((m:ℝ)+1) * (ratio m:ℝ) = (m:ℝ) := by
    unfold ratio
    push_cast
    field_simp
  have hb : ∀ n, ‖term a ((ratio m:ℝ)^2) n‖ ≤
      ((m:ℚ):ℝ)*(ratio m:ℝ)^n := by
    intro n
    rw [Rat.cast_natCast]
    exact main_majorant ha _ _ (by positivity) (by exact_mod_cast ratio_nonneg m)
      (by exact_mod_cast (ratio_lt m).le) hr n
  have h := CentralTail.cutoff_error (term a ((ratio m:ℝ)^2))
    (m:ℚ) (ratio m) (geometricEps k) hm (ratio_nonneg _) (ratio_lt _)
    (geometricEps_pos k) hb
  rw [prefix_cast] at h
  exact h.le

theorem center_error {a : ℕ → ℤ} (ha : Growth a) {D : ℕ} {z : ℂ}
    (hs : Split a D z) (k : ℕ) :
    ‖z - ((center a D k : ℝ) : ℂ)‖ ≤ (radius k : ℝ) := by
  obtain ⟨N, hN, hD, w, hw, h⟩ := hs
  have h1 := main_error ha D k
  have h2 := dual_error ha N D k hN hD hw
  rw [h _ (splitAt_pos (scale_pos D k)), add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  unfold radius
  push_cast
  <;> linarith

theorem radius_shrinks (e : ℝ) (he : 0<e) : ∃ k, (radius k:ℝ)<e := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos he) (by norm_num : (1/2:ℝ)<1)
  refine ⟨k,?_⟩
  have h : ((geometricEps k:ℚ):ℝ)<e/2 := by simpa [geometricEps] using hk
  unfold radius
  push_cast
  <;> linarith

/-- Two proof obligations only. Neither is executable input. -/
structure Valid (B : ℤ) (D : ℕ) (E : WeierstrassCurve ℚ) : Prop where
  growth : Growth (coeff B)
  split : ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L →
    Split (coeff B) D (L 1)

def enclosures (B : ℤ) (D : ℕ) (E : WeierstrassCurve ℚ)
    (v : Valid B D E) : OfficialCentralEnclosures E where
  realCenter := center (coeff B) D
  imagCenter _ := 0
  radius := OldestOpen.Khawwam.Abel.radius
  radius_nonneg k := (mul_pos (by norm_num : (0:ℚ)<2) (geometricEps_pos k)).le
  encloses L hL k := by
    have h := center_error v.growth (v.split L hL) k
    constructor
    · simpa only [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm _).trans h
    · simpa only [Complex.sub_im, Complex.ofReal_im, Rat.cast_zero] using
        (Complex.abs_im_le_norm _).trans h
  shrinks := radius_shrinks

def probe (B : ℤ) (D : ℕ) (E : WeierstrassCurve ℚ) (v : Valid B D E) :
    OfficialCentralNonzeroProbe E :=
  (enclosures B D E v).toProbe

theorem probe_code (B : ℤ) (D : ℕ) (E : WeierstrassCurve ℚ)
    (v : Valid B D E) (k : ℕ) :
    (probe B D E v).hit k = test B D k := rfl

def b26 (n : ℚ) : ℤ := cubeSquareIntegerInput n
def b27 (n : ℚ) : ℤ := -432 * (twoCubesIntegerInput n)^2

def run26 (main : OAI.NumberTheory.BSD.MainStatement) (n : ℚ) (hn : 0<n)
    (D : ℕ) (v : Valid (b26 n) D (cubeSquareCurve (cubeSquareIntegerInput n:ℚ))) :
    CubeSquareDecision n :=
  decideCubeSquareRationalFromNonzeroProbe main n hn (probe _ _ _ v)

def run27 (main : OAI.NumberTheory.BSD.MainStatement) (n : ℚ) (hn : 0<n)
    (D : ℕ) (v : Valid (b27 n) D (twoCubesCurve (twoCubesIntegerInput n:ℚ))) :
    TwoCubesDecision n :=
  decideTwoCubesRationalFromNonzeroProbe main n hn (probe _ _ _ v)

end OldestOpen.Khawwam.Abel
