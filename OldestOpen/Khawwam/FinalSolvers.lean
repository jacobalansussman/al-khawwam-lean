import OldestOpen.Khawwam.HeightRankZero

namespace OldestOpen.Khawwam

def decideCubeSquareWithRankProviders (m : ℤ) (hm : 0 < m)
    (rankTest : RankZeroTest (cubeSquareCurve (m : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ (cubeSquareCurve (m : ℚ)).Point = (a : Cardinal)) : CubeSquareDecision (m : ℚ) :=
  if hz : rankTest.isZero = true then
    decideCubeSquareGivenTorsionHeight m hm
      (torsion_of_finrank_zero_of_finite_rank finiteRank (rankTest.correct.mp hz))
  else
    .yes (findCubeSquareAtPositiveRankChecked (m : ℚ) (by exact_mod_cast hm)
      (fun h => hz (rankTest.correct.mpr h)))

def decideTwoCubesWithRankProviders (m : ℤ) (hm : 0 < m)
    (rankTest : RankZeroTest (twoCubesCurve (m : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ (twoCubesCurve (m : ℚ)).Point = (a : Cardinal)) : TwoCubesDecision (m : ℚ) := by
  if hz : rankTest.isZero = true then
    apply decideTwoCubesGivenTorsionHeight m hm
    have ht := torsion_of_finrank_zero_of_finite_rank finiteRank (rankTest.correct.mp hz)
    have hc : cubeSquareCurve ((-432 * m ^ 2 : ℤ) : ℚ) = twoCubesCurve (m : ℚ) := by
      simp [cubeSquareCurve, twoCubesCurve]
    unfold AllMordellPointsTorsion
    rw [hc]
    exact ht
  else
    exact .yes (findTwoCubesAtPositiveRankChecked (m : ℚ) (by exact_mod_cast hm)
      (fun h => hz (rankTest.correct.mpr h)))

def decideCubeSquareRationalWithRankProviders (n : ℚ) (hn : 0 < n)
    (rankTest : RankZeroTest (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ
      (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point = (a : Cardinal)) : CubeSquareDecision n :=
  match decideCubeSquareWithRankProviders (cubeSquareIntegerInput n)
      (cubeSquareIntegerInput_pos n hn) rankTest finiteRank with
  | .yes w => by
      have w' : CubeSquareWitness (n * (n.den : ℚ) ^ 6) := by
        simpa only [cubeSquare_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((cubeSquare_iff_integerInput n).1 hs)

def decideTwoCubesRationalWithRankProviders (n : ℚ) (hn : 0 < n)
    (rankTest : RankZeroTest (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ
      (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point = (a : Cardinal)) : TwoCubesDecision n :=
  match decideTwoCubesWithRankProviders (twoCubesIntegerInput n)
      (twoCubesIntegerInput_pos n hn) rankTest finiteRank with
  | .yes w => by
      have w' : TwoCubesWitness (n * (n.den : ℚ) ^ 3) := by
        simpa only [twoCubes_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((twoCubes_iff_integerInput n).1 hs)


def decideCubeSquareRationalGivenTorsionHeight (n : ℚ) (hn : 0 < n)
    (hT : AllMordellPointsTorsion (cubeSquareIntegerInput n)) : CubeSquareDecision n :=
  match decideCubeSquareGivenTorsionHeight (cubeSquareIntegerInput n)
      (cubeSquareIntegerInput_pos n hn) hT with
  | .yes w => by
      have w' : CubeSquareWitness (n * (n.den : ℚ) ^ 6) := by
        simpa only [cubeSquare_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((cubeSquare_iff_integerInput n).1 hs)

def decideTwoCubesRationalGivenTorsionHeight (n : ℚ) (hn : 0 < n)
    (hT : AllMordellPointsTorsion (-432 * (twoCubesIntegerInput n) ^ 2)) : TwoCubesDecision n :=
  match decideTwoCubesGivenTorsionHeight (twoCubesIntegerInput n)
      (twoCubesIntegerInput_pos n hn) hT with
  | .yes w => by
      have w' : TwoCubesWitness (n * (n.den : ℚ) ^ 3) := by
        simpa only [twoCubes_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((twoCubes_iff_integerInput n).1 hs)


def decideCubeSquareRationalAtRankZeroChecked (n : ℚ) (hn : 0 < n)
    (hr : Module.rank ℤ (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point = 0) :
    CubeSquareDecision n :=
  decideCubeSquareRationalGivenTorsionHeight n hn
    (allMordellPointsTorsion_of_rank_zero (cubeSquareIntegerInput n) hr)

def decideTwoCubesRationalAtRankZeroChecked (n : ℚ) (hn : 0 < n)
    (hr : Module.rank ℤ (cubeSquareCurve ((-432*(twoCubesIntegerInput n)^2 : ℤ) : ℚ)).Point = 0) :
    TwoCubesDecision n :=
  decideTwoCubesRationalGivenTorsionHeight n hn
    (allMordellPointsTorsion_of_rank_zero (-432*(twoCubesIntegerInput n)^2) hr)

/-- Remaining upstream contract: checked analytic/BSD data and an exact executable central-value test. -/
def decideCubeSquareRationalFromCentral (n : ℚ) (hn : 0 < n)
    {L : ℂ → ℂ} (analytic : AnalyticAt ℂ L 1)
    (bsd : ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
      Module.rank ℤ (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point = (a : Cardinal))
    (central : CentralValueTest L) : CubeSquareDecision n :=
  decideCubeSquareRationalWithRankProviders n hn (rankZeroTestOfCentralValue analytic bsd central)
    (by obtain ⟨a,ha,hr⟩ := bsd; exact ⟨a,hr⟩)

def decideTwoCubesRationalFromCentral (n : ℚ) (hn : 0 < n)
    {L : ℂ → ℂ} (analytic : AnalyticAt ℂ L 1)
    (bsd : ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
      Module.rank ℤ (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point = (a : Cardinal))
    (central : CentralValueTest L) : TwoCubesDecision n :=
  decideTwoCubesRationalWithRankProviders n hn (rankZeroTestOfCentralValue analytic bsd central)
    (by obtain ⟨a,ha,hr⟩ := bsd; exact ⟨a,hr⟩)

end OldestOpen.Khawwam
