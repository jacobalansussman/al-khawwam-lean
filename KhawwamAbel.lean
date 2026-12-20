import NonzeroTailBridge
import KhawwamEuler

/-!
Asymmetric splitting at x = 2 log(1 + 1/m). No transcendental numbers in
the evaluator. The omitted dual sum has norm at most 2⁻ᵏ independently of
the sign and the exact positive level, provided that level is at most D.
-/
namespace OldestOpen.Khawwam.Abel

def Growth (a : ℕ → ℤ) : Prop := ∀ j, |a j| ≤ (j : ℤ)^2

noncomputable def term (a : ℕ → ℤ) (q : ℝ) (n : ℕ) : ℂ :=
  (((a (n+1) : ℝ) / ((n+1 : ℕ) : ℝ) * q^(n+1) : ℝ) : ℂ)

noncomputable def F (a : ℕ → ℤ) (q : ℝ) : ℂ := ∑' n, term a q n

noncomputable def dual (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(4 * Real.pi^2 / ((N : ℝ) * x)))

/-- The identity to be obtained by splitting the Mellin integral.
N and w are existential proof data, never arguments to the runtime loop. -/
def Split (a : ℕ → ℤ) (D : ℕ) (z : ℂ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ N ≤ D ∧ ∃ w : ℂ, ‖w‖ ≤ 1 ∧
    ∀ x : ℝ, 0 < x → z = F a (Real.exp (-x)) + w * F a (dual N x)

theorem term_bound {a : ℕ → ℤ} (ha : Growth a) {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ‖term a q n‖ ≤ ((n+1 : ℕ) : ℝ) * q^(n+1) := by
  have hj : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hb : |(a (n+1) : ℝ)| ≤ ((n+1 : ℕ) : ℝ)^2 := by
    exact_mod_cast ha (n+1)
  rw [term, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos hj, abs_of_nonneg (pow_nonneg hq _)]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hj).mpr (by simpa only [pow_two] using hb)) (pow_nonneg hq _)

/-- n r^n ≤ M, using only (M+1)r=M. -/
theorem weighted_power (M r : ℝ) (hM : 0 ≤ M) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hr : (M+1)*r = M) (n : ℕ) : (n : ℝ)*r^n ≤ M := by
  induction n with
  | zero => simpa using hM
  | succ n ih =>
    calc
      _ = ((n:ℝ)*r^n + r^n)*r := by rw [Nat.cast_succ, pow_succ]; ring
      _ ≤ (M+1)*r := mul_le_mul_of_nonneg_right
        (add_le_add ih (pow_le_one₀ h0 h1)) h0
      _ = M := hr

theorem main_majorant {a : ℕ → ℤ} (ha : Growth a) (M r : ℝ)
    (hM : 0 ≤ M) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hr : (M+1)*r = M) (n : ℕ) :
    ‖term a (r^2) n‖ ≤ M*r^n := by
  refine (term_bound ha (sq_nonneg r) n).trans ?_
  calc
    _ = (((n+1 : ℕ):ℝ)*r^(n+1))*r^(n+1) := by
      rw [← pow_mul, mul_comm 2 (n+1), pow_mul, pow_two (r ^ (n+1)), mul_assoc]
    _ ≤ M*r^(n+1) := mul_le_mul_of_nonneg_right
      (weighted_power M r hM h0 h1 hr (n+1)) (pow_nonneg h0 _)
    _ ≤ M*r^n := mul_le_mul_of_nonneg_left
      (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h0 _) h1) hM

theorem small_F {a : ℕ → ℤ} (ha : Growth a) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1/4) : ‖F a u‖ ≤ 4*u := by
  have hg : HasSum (fun n : ℕ => (2*u)*(1/2:ℝ)^n) (4*u) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)).mul_left (2*u) using 1
    ring
  unfold F
  refine tsum_of_norm_bounded hg ?_
  intro n
  have hw := weighted_power 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (n+1)
  calc
    _ ≤ ((n+1:ℕ):ℝ)*u^(n+1) := term_bound ha hu0 n
    _ ≤ ((n+1:ℕ):ℝ)*((1/4:ℝ)^n*u) := by
      rw [pow_succ u]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu1 n) hu0) (by positivity)
    _ = (((n+1:ℕ):ℝ)*(1/2:ℝ)^(n+1))*((2*u)*(1/2:ℝ)^n) := by
      rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num, mul_pow, pow_succ]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hw

def scale (D k : ℕ) : ℕ := D*(k+2)/18 + 1
def ratio (m : ℕ) : ℚ := (m:ℚ) / ((m:ℚ)+1)
noncomputable def splitAt (m : ℕ) : ℝ := 2 * Real.log (1 + 1/(m:ℝ))

theorem scale_pos (D k : ℕ) : 0 < scale D k := Nat.succ_pos _
theorem ratio_nonneg (m : ℕ) : 0 ≤ ratio m := by unfold ratio; positivity
theorem ratio_lt (m : ℕ) : ratio m < 1 := by
  unfold ratio
  exact (div_lt_iff₀ (by positivity : (0:ℚ) < m+1)).mpr (by linarith)

theorem splitAt_pos {m : ℕ} (hm : 0 < m) : 0 < splitAt m := by
  unfold splitAt
  exact mul_pos (by norm_num) (Real.log_pos (by
    have h : (0:ℝ) < 1 / m := by positivity
    linarith))

theorem exp_splitAt {m : ℕ} (hm : 0 < m) :
    Real.exp (-splitAt m) = (ratio m : ℝ)^2 := by
  have hn : (m:ℝ) ≠ 0 := by positivity
  unfold splitAt ratio
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity)]
  push_cast
  have h : (1 + 1/(m:ℝ)) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem dual_small (N D k : ℕ) (hN : 0<N) (hD : N ≤ D) :
    dual N (splitAt (scale D k)) ≤ (1/2:ℝ)^(k+2) := by
  let m := scale D k
  have hm : 0 < m := scale_pos D k
  have hx := splitAt_pos hm
  have hmx : splitAt m * (m:ℝ) ≤ 2 := by
    have ht := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1/(m:ℝ))
    have hu : splitAt m ≤ 2 / (m:ℝ) := by
      unfold splitAt
      simp only [div_eq_mul_inv] at ht ⊢
      linarith
    exact (le_div_iff₀ (by positivity : (0:ℝ) < m)).mp hu
  have hs : N*(k+2) ≤ 18*m := by
    refine (Nat.mul_le_mul_right (k+2) hD).trans ?_
    dsimp [m, scale]
    omega
  have hs' : (N:ℝ)*((k+2 : ℕ):ℝ) ≤ 18*(m:ℝ) := by exact_mod_cast hs
  have hp : (36:ℝ) ≤ 4*Real.pi^2  := by
    have h : (3:ℝ)^2 ≤ Real.pi^2 :=
      pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2
    linarith
  have he : ((k+2:ℕ):ℝ) ≤ 4*Real.pi^2 / ((N:ℝ) * splitAt m) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (N:ℝ)*splitAt m)).mpr
    calc
      _ = ((N:ℝ)*((k+2:ℕ):ℝ))*splitAt m := by ring
      _ ≤ 18*(m:ℝ)*splitAt m := mul_le_mul_of_nonneg_right hs' hx.le
      _ ≤ 36 := by linarith
      _ ≤ _ := hp
  have he1 : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  calc
    dual N (splitAt (scale D k)) ≤ Real.exp (((k+2:ℕ):ℝ) * (-1)) :=
      Real.exp_le_exp.mpr (by rw [mul_neg_one]; exact neg_le_neg he)
    _ = Real.exp (-1)^(k+2) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he1 _

theorem dual_error {a : ℕ → ℤ} (ha : Growth a) (N D k : ℕ)
    (hN : 0<N) (hD : N ≤ D) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w * F a (dual N (splitAt (scale D k)))‖ ≤ (geometricEps k : ℝ) := by
  have hu := dual_small N D k hN hD
  have ht : (1/2:ℝ)^(k+2) ≤ 1/4 := by
    rw [pow_add]
    have hh : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
  refine (small_F ha (Real.exp_pos _).le (hu.trans ht)).trans ?_
  unfold geometricEps
  push_cast
  rw [pow_add] at hu
  unfold dual at hu
  linarith

end OldestOpen.Khawwam.Abel
