import OldestOpen.Khawwam.PositiveSearch

/-!
Finite arithmetic search for the rank-zero branch. Completeness is conditional
on the explicitly named Mordell specialization of Nagell-Lutz and on all rational
points being torsion. Neither input is asserted or supplied by this file.
-/
namespace OldestOpen.Khawwam

/-- A deliberately loose, explicit integral search bound. -/
def mordellBound (B : ℤ) : ℤ := 432 * B ^ 2 + |B| + 1

def boundedMordellPoints (B : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-mordellBound B) (mordellBound B)).product
    (Finset.Icc (-mordellBound B) (mordellBound B))).filter
      fun p => p.2 ^ 2 = p.1 ^ 3 + B

theorem mem_boundedMordellPoints (B x y : ℤ) :
    (x, y) ∈ boundedMordellPoints B ↔
      (-mordellBound B ≤ x ∧ x ≤ mordellBound B) ∧
      (-mordellBound B ≤ y ∧ y ≤ mordellBound B) ∧ y ^ 2 = x ^ 3 + B := by
  simp [boundedMordellPoints, and_assoc]

/-- Pure integer arithmetic: the Nagell-Lutz divisibility conclusion yields a finite box. -/
theorem nagellLutz_integer_bounds (B x y : ℤ) (hB : B ≠ 0)
    (he : y ^ 2 = x ^ 3 + B) (hy : y = 0 ∨ y ^ 2 ∣ 432 * B ^ 2) :
    (-mordellBound B ≤ x ∧ x ≤ mordellBound B) ∧
      (-mordellBound B ≤ y ∧ y ≤ mordellBound B) := by
  have hD : 0 < 432 * B ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hB)
  have hy2 : y ^ 2 ≤ 432 * B ^ 2 := by
    rcases hy with rfl | hd
    · nlinarith
    · exact Int.le_of_dvd hD hd
  have habs : 0 ≤ |B| := abs_nonneg B
  have hB1 : B ≤ |B| := le_abs_self B
  have hB2 : -|B| ≤ B := neg_abs_le B
  have hybounds : -mordellBound B ≤ y ∧ y ≤ mordellBound B := by
    dsimp [mordellBound]
    constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]
  refine ⟨?_, hybounds⟩
  dsimp [mordellBound]
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · subst x; constructor <;> nlinarith
    · have hx1 : 0 ≤ x - 1 := by omega
      have hc := mul_nonneg hx1 (show 0 ≤ x ^ 2 + x by nlinarith [sq_nonneg x])
      constructor <;> nlinarith [sq_nonneg y]
  · have hx1 : 0 ≤ -x - 1 := by omega
    have hc := mul_nonneg hx1 (show 0 ≤ (-x) ^ 2 + (-x) by nlinarith [sq_nonneg x])
    constructor <;> nlinarith [sq_nonneg y]

/-- The standard torsion theorem still to be imported/proved. The discriminant's
sign has been removed: for y²=x³+B, |Δ|=432 B². This is a one-way theorem. -/
def MordellNagellLutz (B : ℤ) : Prop :=
  ∀ (X Y : ℚ) (h : (cubeSquareCurve (B : ℚ)).Nonsingular X Y),
    IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some X Y h) →
      ∃ x y : ℤ, X = (x : ℚ) ∧ Y = (y : ℚ) ∧
        (y = 0 ∨ y ^ 2 ∣ 432 * B ^ 2)

/-- This is the group-theoretic input expected from a justified rank-zero result,
not a replacement for a rank computation or a theorem proved here. -/
def AllMordellPointsTorsion (B : ℤ) : Prop :=
  ∀ P : (cubeSquareCurve (B : ℚ)).Point, IsOfFinAddOrder P

theorem isOfFinAddOrder_of_moduleIsTorsion {G : Type*} [AddCommGroup G]
    (h : Module.IsTorsion ℤ G) (P : G) : IsOfFinAddOrder P := by
  obtain ⟨a, ha⟩ := h (x := P)
  apply isOfFinAddOrder_iff_zsmul_eq_zero.mpr
  refine ⟨(a : ℤ), ?_, ?_⟩
  · simp
  · exact ha

theorem allMordellPointsTorsion_of_rank_zero (B : ℤ)
    (h : Module.rank ℤ (cubeSquareCurve (B : ℚ)).Point = 0) : AllMordellPointsTorsion B := by
  intro P
  exact isOfFinAddOrder_of_moduleIsTorsion
    ((Module.rank_eq_zero_iff_isTorsion (R := ℤ)).mp h) P

theorem allMordellPointsTorsion_of_finrank_zero (B : ℤ)
    [Module.Finite ℤ (cubeSquareCurve (B : ℚ)).Point]
    (h : Module.finrank ℤ (cubeSquareCurve (B : ℚ)).Point = 0) : AllMordellPointsTorsion B := by
  intro P
  exact isOfFinAddOrder_of_moduleIsTorsion
    ((Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp h) P

theorem rational_point_in_boundedMordellPoints (B : ℤ) (hB : B ≠ 0)
    (hNL : MordellNagellLutz B) (hT : AllMordellPointsTorsion B)
    (X Y : ℚ) (he : Y ^ 2 = X ^ 3 + (B : ℚ)) :
    ∃ x y : ℤ, X = (x : ℚ) ∧ Y = (y : ℚ) ∧ (x, y) ∈ boundedMordellPoints B := by
  let _ := cubeSquareCurve_isElliptic (B : ℚ) (by exact_mod_cast hB)
  have heq : (cubeSquareCurve (B : ℚ)).Equation X Y := (cubeSquareCurve_equation _ _ _).2 he
  have hns := (cubeSquareCurve (B : ℚ)).equation_iff_nonsingular.mp heq
  obtain ⟨x, y, hx, hy, hdiv⟩ := hNL X Y hns (hT (.some X Y hns))
  have hei : y ^ 2 = x ^ 3 + B := by
    rw [hx, hy] at he
    exact_mod_cast he
  exact ⟨x, y, hx, hy, (mem_boundedMordellPoints B x y).2
    ⟨(nagellLutz_integer_bounds B x y hB hei hdiv).1,
      (nagellLutz_integer_bounds B x y hB hei hdiv).2, hei⟩⟩

/-- No assertion is made that all candidates are torsion. At rank zero they
include every rational affine point, which is sufficient for the region test. -/
def cubeSquareCandidates (m : ℤ) : Finset (ℤ × ℤ) :=
  (boundedMordellPoints m).filter fun p => p.1 < 0 ∧ 0 < p.2

def twoCubesCandidates (m : ℤ) : Finset (ℤ × ℤ) :=
  (boundedMordellPoints (-432 * m ^ 2)).filter
    fun p => 0 < p.1 ∧ -(36 * m) < p.2 ∧ p.2 < 36 * m

theorem mem_cubeSquareCandidates (m x y : ℤ) :
    (x, y) ∈ cubeSquareCandidates m ↔
      (x, y) ∈ boundedMordellPoints m ∧ x < 0 ∧ 0 < y := by
  simp only [cubeSquareCandidates, Finset.mem_filter]

theorem mem_twoCubesCandidates (m x y : ℤ) :
    (x, y) ∈ twoCubesCandidates m ↔
      (x, y) ∈ boundedMordellPoints (-432 * m ^ 2) ∧
        0 < x ∧ -(36 * m) < y ∧ y < 36 * m := by
  simp only [twoCubesCandidates, Finset.mem_filter]

def cubeSquareCandidateWitness (m : ℤ) (p : ℤ × ℤ) (hp : p ∈ cubeSquareCandidates m) :
    CubeSquareWitness (m : ℚ) := by
  obtain ⟨hbox, hx, hy⟩ := Finset.mem_filter.mp hp
  have he := ((mem_boundedMordellPoints m p.1 p.2).mp hbox).2.2
  apply CubeSquareRegion.toWitness
  exact ⟨p.1, p.2, by exact_mod_cast hx, by exact_mod_cast hy, by exact_mod_cast he⟩

def twoCubesCandidateWitness (m : ℤ) (p : ℤ × ℤ) (hp : p ∈ twoCubesCandidates m) :
    TwoCubesWitness (m : ℚ) := by
  obtain ⟨hbox, hx, hlo, hhi⟩ := Finset.mem_filter.mp hp
  have he := ((mem_boundedMordellPoints (-432 * m ^ 2) p.1 p.2).mp hbox).2.2
  apply TwoCubesRegion.toWitness
  exact ⟨p.1, p.2, by exact_mod_cast hx, by exact_mod_cast hlo, by exact_mod_cast hhi,
    by exact_mod_cast (show p.2 ^ 2 = p.1 ^ 3 - 432 * m ^ 2 by linarith [he])⟩

theorem cubeSquare_candidates_complete (m : ℤ) (hm : 0 < m)
    (hNL : MordellNagellLutz m) (hT : AllMordellPointsTorsion m) :
    HasCubeSquare (m : ℚ) ↔ (cubeSquareCandidates m).Nonempty := by
  constructor
  · intro h
    obtain ⟨p⟩ := (cubeSquare_iff_region (m : ℚ)).mp h
    obtain ⟨x, y, hx, hy, hmem⟩ := rational_point_in_boundedMordellPoints m (ne_of_gt hm)
      hNL hT p.X p.Y p.equation
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨hmem, ?_, ?_⟩⟩
    · have hh := p.X_neg; rw [hx] at hh; exact_mod_cast hh
    · have hh := p.Y_pos; rw [hy] at hh; exact_mod_cast hh
  · rintro ⟨p, hp⟩
    let w := cubeSquareCandidateWitness m p hp
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩

theorem twoCubes_candidates_complete (m : ℤ) (hm : 0 < m)
    (hNL : MordellNagellLutz (-432 * m ^ 2))
    (hT : AllMordellPointsTorsion (-432 * m ^ 2)) :
    HasTwoCubes (m : ℚ) ↔ (twoCubesCandidates m).Nonempty := by
  constructor
  · intro h
    obtain ⟨p⟩ := (twoCubes_iff_region (m : ℚ) (by exact_mod_cast hm)).mp h
    have hB : -432 * m ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt hm))
    have he : p.Y ^ 2 = p.X ^ 3 + ((-432 * m ^ 2 : ℤ) : ℚ) := by
      push_cast
      nlinarith [p.equation]
    obtain ⟨x, y, hx, hy, hmem⟩ := rational_point_in_boundedMordellPoints
      (-432 * m ^ 2) hB hNL hT p.X p.Y he
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨hmem, ?_, ?_, ?_⟩⟩
    · have hh := p.X_pos; rw [hx] at hh; exact_mod_cast hh
    · have hh := p.lower; rw [hy] at hh; exact_mod_cast hh
    · have hh := p.upper; rw [hy] at hh; exact_mod_cast hh
  · rintro ⟨p, hp⟩
    let w := twoCubesCandidateWitness m p hp
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩

inductive CubeSquareDecision (n : ℚ) where
  | yes (w : CubeSquareWitness n)
  | no (h : ¬ HasCubeSquare n)

inductive TwoCubesDecision (n : ℚ) where
  | yes (w : TwoCubesWitness n)
  | no (h : ¬ HasTwoCubes n)

/-- Finite, executable decision with witness, conditional on the named external
standard-theorem and torsion inputs. These inputs are not proved here. -/
def decideCubeSquareGivenTorsion (m : ℤ) (hm : 0 < m)
    (hNL : MordellNagellLutz m) (hT : AllMordellPointsTorsion m) :
    CubeSquareDecision (m : ℚ) :=
  if h : (cubeSquareCandidates m).Nonempty then
    .yes (findCubeSquare (m : ℚ) ((cubeSquare_candidates_complete m hm hNL hT).2 h))
  else
    .no fun hsol => h ((cubeSquare_candidates_complete m hm hNL hT).1 hsol)

def decideTwoCubesGivenTorsion (m : ℤ) (hm : 0 < m)
    (hNL : MordellNagellLutz (-432 * m ^ 2))
    (hT : AllMordellPointsTorsion (-432 * m ^ 2)) :
    TwoCubesDecision (m : ℚ) :=
  if h : (twoCubesCandidates m).Nonempty then
    .yes (findTwoCubes (m : ℚ) ((twoCubes_candidates_complete m hm hNL hT).2 h))
  else
    .no fun hsol => h ((twoCubes_candidates_complete m hm hNL hT).1 hsol)

/-- Rational-input wrapper: the group-theoretic hypotheses apply to the explicitly
normalized integral model, not silently to a different curve. -/
def decideCubeSquareRationalGivenTorsion (n : ℚ) (hn : 0 < n)
    (hNL : MordellNagellLutz (cubeSquareIntegerInput n))
    (hT : AllMordellPointsTorsion (cubeSquareIntegerInput n)) : CubeSquareDecision n :=
  match decideCubeSquareGivenTorsion (cubeSquareIntegerInput n)
      (cubeSquareIntegerInput_pos n hn) hNL hT with
  | .yes w => by
      have w' : CubeSquareWitness (n * (n.den : ℚ) ^ 6) := by
        simpa only [cubeSquare_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((cubeSquare_iff_integerInput n).1 hs)

def decideTwoCubesRationalGivenTorsion (n : ℚ) (hn : 0 < n)
    (hNL : MordellNagellLutz (-432 * (twoCubesIntegerInput n) ^ 2))
    (hT : AllMordellPointsTorsion (-432 * (twoCubesIntegerInput n) ^ 2)) : TwoCubesDecision n :=
  match decideTwoCubesGivenTorsion (twoCubesIntegerInput n)
      (twoCubesIntegerInput_pos n hn) hNL hT with
  | .yes w => by
      have w' : TwoCubesWitness (n * (n.den : ℚ) ^ 3) := by
        simpa only [twoCubes_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((twoCubes_iff_integerInput n).1 hs)

/-- Rank-zero interface using actual cardinal rank, with no hidden finite-generation assumption. -/
def decideCubeSquareAtRankZero (m : ℤ) (hm : 0 < m) (hNL : MordellNagellLutz m)
    (hr : Module.rank ℤ (cubeSquareCurve (m : ℚ)).Point = 0) : CubeSquareDecision (m : ℚ) :=
  decideCubeSquareGivenTorsion m hm hNL (allMordellPointsTorsion_of_rank_zero m hr)

def decideTwoCubesAtRankZero (m : ℤ) (hm : 0 < m)
    (hNL : MordellNagellLutz (-432 * m ^ 2))
    (hr : Module.rank ℤ (cubeSquareCurve ((-432 * m ^ 2 : ℤ) : ℚ)).Point = 0) :
    TwoCubesDecision (m : ℚ) :=
  decideTwoCubesGivenTorsion m hm hNL
    (allMordellPointsTorsion_of_rank_zero (-432 * m ^ 2) hr)

def decideCubeSquareRationalAtRankZero (n : ℚ) (hn : 0 < n)
    (hNL : MordellNagellLutz (cubeSquareIntegerInput n))
    (hr : Module.rank ℤ (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point = 0) :
    CubeSquareDecision n :=
  decideCubeSquareRationalGivenTorsion n hn hNL
    (allMordellPointsTorsion_of_rank_zero (cubeSquareIntegerInput n) hr)

def decideTwoCubesRationalAtRankZero (n : ℚ) (hn : 0 < n)
    (hNL : MordellNagellLutz (-432 * (twoCubesIntegerInput n) ^ 2))
    (hr : Module.rank ℤ
      (cubeSquareCurve ((-432 * (twoCubesIntegerInput n) ^ 2 : ℤ) : ℚ)).Point = 0) :
    TwoCubesDecision n :=
  decideTwoCubesRationalGivenTorsion n hn hNL
    (allMordellPointsTorsion_of_rank_zero (-432 * (twoCubesIntegerInput n) ^ 2) hr)

end OldestOpen.Khawwam
