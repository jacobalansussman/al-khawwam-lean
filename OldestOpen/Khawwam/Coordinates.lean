import Mathlib

/-!
Exact positive-rational predicates and coordinate bridges for Al-Khawwam 26 and 27.
This file does not assert a decision procedure or import a BSD theorem.
-/
namespace OldestOpen.Khawwam

structure CubeSquareWitness (n : ℚ) where
  x : ℚ
  y : ℚ
  x_pos : 0 < x
  y_pos : 0 < y
  equation : x ^ 3 + y ^ 2 = n

structure TwoCubesWitness (n : ℚ) where
  x : ℚ
  y : ℚ
  x_pos : 0 < x
  y_pos : 0 < y
  equation : x ^ 3 + y ^ 3 = n

def HasCubeSquare (n : ℚ) : Prop := ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 2 = n

def HasTwoCubes (n : ℚ) : Prop := ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 3 = n

/-- An affine rational point in exactly the positive-solution region. -/
structure CubeSquareRegion (n : ℚ) where
  X : ℚ
  Y : ℚ
  X_neg : X < 0
  Y_pos : 0 < Y
  equation : Y ^ 2 = X ^ 3 + n

/-- The region excludes infinity, X = 0, and zero or negative summands. -/
structure TwoCubesRegion (n : ℚ) where
  X : ℚ
  Y : ℚ
  X_pos : 0 < X
  lower : -(36 * n) < Y
  upper : Y < 36 * n
  equation : Y ^ 2 = X ^ 3 - 432 * n ^ 2

def CubeSquareWitness.toRegion {n : ℚ} (w : CubeSquareWitness n) : CubeSquareRegion n where
  X := -w.x
  Y := w.y
  X_neg := neg_neg_of_pos w.x_pos
  Y_pos := w.y_pos
  equation := by nlinarith [w.equation]

def CubeSquareRegion.toWitness {n : ℚ} (p : CubeSquareRegion n) : CubeSquareWitness n where
  x := -p.X
  y := p.Y
  x_pos := neg_pos.mpr p.X_neg
  y_pos := p.Y_pos
  equation := by nlinarith [p.equation]

def TwoCubesWitness.toRegion {n : ℚ} (hn : 0 < n) (w : TwoCubesWitness n) : TwoCubesRegion n where
  X := 12 * n / (w.x + w.y)
  Y := 36 * n * (w.x - w.y) / (w.x + w.y)
  X_pos := div_pos (by linarith) (add_pos w.x_pos w.y_pos)
  lower := by
    apply (lt_div_iff₀ (add_pos w.x_pos w.y_pos)).2
    nlinarith [mul_pos hn w.x_pos]
  upper := by
    apply (div_lt_iff₀ (add_pos w.x_pos w.y_pos)).2
    nlinarith [mul_pos hn w.y_pos]
  equation := by
    rcases w with ⟨x, y, hx, hy, he⟩
    dsimp only
    have hs : x + y ≠ 0 := ne_of_gt (add_pos hx hy)
    rw [← he]
    field_simp
    ring

def TwoCubesRegion.toWitness {n : ℚ} (p : TwoCubesRegion n) : TwoCubesWitness n where
  x := (36 * n + p.Y) / (6 * p.X)
  y := (36 * n - p.Y) / (6 * p.X)
  x_pos := div_pos (by linarith [p.lower]) (mul_pos (by norm_num) p.X_pos)
  y_pos := div_pos (by linarith [p.upper]) (mul_pos (by norm_num) p.X_pos)
  equation := by
    have hX : p.X ≠ 0 := ne_of_gt p.X_pos
    calc
      ((36 * n + p.Y) / (6 * p.X)) ^ 3 + ((36 * n - p.Y) / (6 * p.X)) ^ 3 =
          n * (p.Y ^ 2 + 432 * n ^ 2) / p.X ^ 3 := by field_simp; ring
      _ = n := by
        rw [show p.Y ^ 2 + 432 * n ^ 2 = p.X ^ 3 by linarith [p.equation]]
        field_simp

/-- Both directions preserve strict positivity, not just rational solvability. -/
theorem cubeSquare_iff_region (n : ℚ) :
    HasCubeSquare n ↔ Nonempty (CubeSquareRegion n) := by
  constructor
  · rintro ⟨x, y, hx, hy, he⟩
    exact ⟨(CubeSquareWitness.mk x y hx hy he).toRegion⟩
  · rintro ⟨p⟩
    exact ⟨p.toWitness.x, p.toWitness.y, p.toWitness.x_pos,
      p.toWitness.y_pos, p.toWitness.equation⟩

theorem twoCubes_iff_region (n : ℚ) (hn : 0 < n) :
    HasTwoCubes n ↔ Nonempty (TwoCubesRegion n) := by
  constructor
  · rintro ⟨x, y, hx, hy, he⟩
    exact ⟨(TwoCubesWitness.mk x y hx hy he).toRegion hn⟩
  · rintro ⟨p⟩
    exact ⟨p.toWitness.x, p.toWitness.y, p.toWitness.x_pos,
      p.toWitness.y_pos, p.toWitness.equation⟩

/-- Executable candidate verification. None means this candidate failed, not that n is impossible. -/
def checkCubeSquare (n x y : ℚ) : Option (CubeSquareWitness n) :=
  if hx : 0 < x then
    if hy : 0 < y then
      if he : x ^ 3 + y ^ 2 = n then some ⟨x, y, hx, hy, he⟩ else none
    else none
  else none

def checkTwoCubes (n x y : ℚ) : Option (TwoCubesWitness n) :=
  if hx : 0 < x then
    if hy : 0 < y then
      if he : x ^ 3 + y ^ 3 = n then some ⟨x, y, hx, hy, he⟩ else none
    else none
  else none

/-- Weighted scaling for the cube-plus-square family. -/
def CubeSquareWitness.scale {n : ℚ} (w : CubeSquareWitness n) (q : ℚ) (hq : 0 < q) :
    CubeSquareWitness (n * q ^ 6) where
  x := w.x * q ^ 2
  y := w.y * q ^ 3
  x_pos := mul_pos w.x_pos (pow_pos hq _)
  y_pos := mul_pos w.y_pos (pow_pos hq _)
  equation := by nlinarith [congrArg (fun t : ℚ => t * q ^ 6) w.equation]

def CubeSquareWitness.unscale {n q : ℚ} (w : CubeSquareWitness (n * q ^ 6)) (hq : 0 < q) :
    CubeSquareWitness n where
  x := w.x / q ^ 2
  y := w.y / q ^ 3
  x_pos := div_pos w.x_pos (pow_pos hq _)
  y_pos := div_pos w.y_pos (pow_pos hq _)
  equation := by
    have hq0 := ne_of_gt hq
    calc
      (w.x / q ^ 2) ^ 3 + (w.y / q ^ 3) ^ 2 = (w.x ^ 3 + w.y ^ 2) / q ^ 6 := by
        field_simp
      _ = n := by rw [w.equation]; field_simp

/-- Cubic scaling for the two-cubes family. -/
def TwoCubesWitness.scale {n : ℚ} (w : TwoCubesWitness n) (q : ℚ) (hq : 0 < q) :
    TwoCubesWitness (n * q ^ 3) where
  x := w.x * q
  y := w.y * q
  x_pos := mul_pos w.x_pos hq
  y_pos := mul_pos w.y_pos hq
  equation := by nlinarith [congrArg (fun t : ℚ => t * q ^ 3) w.equation]

def TwoCubesWitness.unscale {n q : ℚ} (w : TwoCubesWitness (n * q ^ 3)) (hq : 0 < q) :
    TwoCubesWitness n where
  x := w.x / q
  y := w.y / q
  x_pos := div_pos w.x_pos hq
  y_pos := div_pos w.y_pos hq
  equation := by
    have hq0 := ne_of_gt hq
    calc
      (w.x / q) ^ 3 + (w.y / q) ^ 3 = (w.x ^ 3 + w.y ^ 3) / q ^ 3 := by
        field_simp
      _ = n := by rw [w.equation]; field_simp

theorem cubeSquare_iff_scaled (n q : ℚ) (hq : 0 < q) :
    HasCubeSquare n ↔ HasCubeSquare (n * q ^ 6) := by
  constructor
  · rintro ⟨x, y, hx, hy, he⟩
    let w := (CubeSquareWitness.mk x y hx hy he).scale q hq
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩
  · rintro ⟨x, y, hx, hy, he⟩
    let w := (CubeSquareWitness.mk x y hx hy he).unscale hq
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩

theorem twoCubes_iff_scaled (n q : ℚ) (hq : 0 < q) :
    HasTwoCubes n ↔ HasTwoCubes (n * q ^ 3) := by
  constructor
  · rintro ⟨x, y, hx, hy, he⟩
    let w := (TwoCubesWitness.mk x y hx hy he).scale q hq
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩
  · rintro ⟨x, y, hx, hy, he⟩
    let w := (TwoCubesWitness.mk x y hx hy he).unscale hq
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩

/-- Explicit integer input obtained from a reduced rational input; no factorization is needed. -/
def cubeSquareIntegerInput (n : ℚ) : ℤ := n.num * (n.den : ℤ) ^ 5

def twoCubesIntegerInput (n : ℚ) : ℤ := n.num * (n.den : ℤ) ^ 2

theorem cubeSquare_input_scale (n : ℚ) :
    n * (n.den : ℚ) ^ 6 = (cubeSquareIntegerInput n : ℚ) := by
  have hd : (n.den : ℚ) ≠ 0 := by exact_mod_cast n.den_nz
  calc
    n * (n.den : ℚ) ^ 6 = ((n.num : ℚ) / (n.den : ℚ)) * (n.den : ℚ) ^ 6 :=
      congrArg (fun x : ℚ => x * (n.den : ℚ) ^ 6) (Rat.num_div_den n).symm
    _ = (cubeSquareIntegerInput n : ℚ) := by
      simp only [cubeSquareIntegerInput, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp

theorem twoCubes_input_scale (n : ℚ) :
    n * (n.den : ℚ) ^ 3 = (twoCubesIntegerInput n : ℚ) := by
  have hd : (n.den : ℚ) ≠ 0 := by exact_mod_cast n.den_nz
  calc
    n * (n.den : ℚ) ^ 3 = ((n.num : ℚ) / (n.den : ℚ)) * (n.den : ℚ) ^ 3 :=
      congrArg (fun x : ℚ => x * (n.den : ℚ) ^ 3) (Rat.num_div_den n).symm
    _ = (twoCubesIntegerInput n : ℚ) := by
      simp only [twoCubesIntegerInput, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp

theorem cubeSquare_iff_integerInput (n : ℚ) :
    HasCubeSquare n ↔ HasCubeSquare (cubeSquareIntegerInput n : ℚ) := by
  rw [← cubeSquare_input_scale]
  exact cubeSquare_iff_scaled n (n.den : ℚ) (by exact_mod_cast n.pos)

theorem twoCubes_iff_integerInput (n : ℚ) :
    HasTwoCubes n ↔ HasTwoCubes (twoCubesIntegerInput n : ℚ) := by
  rw [← twoCubes_input_scale]
  exact twoCubes_iff_scaled n (n.den : ℚ) (by exact_mod_cast n.pos)

theorem cubeSquareIntegerInput_pos (n : ℚ) (hn : 0 < n) : 0 < cubeSquareIntegerInput n := by
  exact mul_pos (Rat.num_pos.mpr hn) (pow_pos (by exact_mod_cast n.pos) _)

theorem twoCubesIntegerInput_pos (n : ℚ) (hn : 0 < n) : 0 < twoCubesIntegerInput n := by
  exact mul_pos (Rat.num_pos.mpr hn) (pow_pos (by exact_mod_cast n.pos) _)

def cubeSquareCurve (n : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, n⟩

def twoCubesCurve (n : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, -432 * n ^ 2⟩

theorem shortCurve_discriminant (b : ℚ) :
    (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve ℚ).Δ = -432 * b ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem cubeSquareCurve_isElliptic (n : ℚ) (hn : n ≠ 0) : (cubeSquareCurve n).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  rw [cubeSquareCurve, shortCurve_discriminant]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)

theorem twoCubesCurve_isElliptic (n : ℚ) (hn : n ≠ 0) : (twoCubesCurve n).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  rw [twoCubesCurve, shortCurve_discriminant]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))

theorem cubeSquareCurve_equation (n X Y : ℚ) :
    (cubeSquareCurve n).Equation X Y ↔ Y ^ 2 = X ^ 3 + n := by
  simp [WeierstrassCurve.Affine.equation_iff, cubeSquareCurve]

theorem twoCubesCurve_equation (n X Y : ℚ) :
    (twoCubesCurve n).Equation X Y ↔ Y ^ 2 = X ^ 3 - 432 * n ^ 2 := by
  simp [WeierstrassCurve.Affine.equation_iff, twoCubesCurve, sub_eq_add_neg]

end OldestOpen.Khawwam
