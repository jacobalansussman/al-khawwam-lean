import OldestOpen.Khawwam.RationalReachability

namespace OldestOpen.Khawwam

/-- Geometry is proved; the exact rank test, finite rank, and Nagell–Lutz remain explicit inputs. -/
def decideCubeSquareWithArithmeticProviders (m : ℤ) (hm : 0 < m)
    (rankTest : RankZeroTest (cubeSquareCurve (m : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ (cubeSquareCurve (m : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz m) : CubeSquareDecision (m : ℚ) :=
  if hz : rankTest.isZero = true then
    decideCubeSquareGivenTorsion m hm hNL
      (torsion_of_finrank_zero_of_finite_rank finiteRank (rankTest.correct.mp hz))
  else
    .yes (findCubeSquareAtPositiveRankChecked (m : ℚ) (by exact_mod_cast hm)
      (fun h => hz (rankTest.correct.mpr h)))

def decideTwoCubesWithArithmeticProviders (m : ℤ) (hm : 0 < m)
    (rankTest : RankZeroTest (twoCubesCurve (m : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ (twoCubesCurve (m : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz (-432 * m ^ 2)) : TwoCubesDecision (m : ℚ) := by
  if hz : rankTest.isZero = true then
    apply decideTwoCubesGivenTorsion m hm hNL
    have ht := torsion_of_finrank_zero_of_finite_rank finiteRank (rankTest.correct.mp hz)
    have hc : cubeSquareCurve ((-432 * m ^ 2 : ℤ) : ℚ) = twoCubesCurve (m : ℚ) := by
      simp [cubeSquareCurve, twoCubesCurve]
    unfold AllMordellPointsTorsion
    rw [hc]
    exact ht
  else
    exact .yes (findTwoCubesAtPositiveRankChecked (m : ℚ) (by exact_mod_cast hm)
      (fun h => hz (rankTest.correct.mpr h)))

def decideCubeSquareRationalWithArithmeticProviders (n : ℚ) (hn : 0 < n)
    (rankTest : RankZeroTest (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ
      (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz (cubeSquareIntegerInput n)) : CubeSquareDecision n :=
  match decideCubeSquareWithArithmeticProviders (cubeSquareIntegerInput n)
      (cubeSquareIntegerInput_pos n hn) rankTest finiteRank hNL with
  | .yes w => by
      have w' : CubeSquareWitness (n * (n.den : ℚ) ^ 6) := by
        simpa only [cubeSquare_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((cubeSquare_iff_integerInput n).1 hs)

def decideTwoCubesRationalWithArithmeticProviders (n : ℚ) (hn : 0 < n)
    (rankTest : RankZeroTest (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ
      (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz (-432 * (twoCubesIntegerInput n) ^ 2)) : TwoCubesDecision n :=
  match decideTwoCubesWithArithmeticProviders (twoCubesIntegerInput n)
      (twoCubesIntegerInput_pos n hn) rankTest finiteRank hNL with
  | .yes w => by
      have w' : TwoCubesWitness (n * (n.den : ℚ) ^ 3) := by
        simpa only [twoCubes_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((twoCubes_iff_integerInput n).1 hs)


/-- Abstract finiteness from the verified height/Northcott theory.
This supplies neither a computable torsion enumeration nor a numerical search bound. -/
theorem rationalMordell_torsion_finite (B : ℚ) (hB : B ≠ 0) :
    Finite (AddCommGroup.torsion (cubeSquareCurve B).Point) := by
  letI := cubeSquareCurve_isElliptic B hB
  exact WeierstrassCurve.Affine.finite_torsion

end OldestOpen.Khawwam
