import OAI.NumberTheory.BSD.Statement
import OldestOpen.Khawwam.FinalSolvers

namespace OldestOpen.Khawwam

/-- Adapter over the exact official statement; main is still an explicit upstream input. -/
theorem officialAnalyticRankInputs
    (main : OAI.NumberTheory.BSD.MainStatement)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : OAI.NumberTheory.EllipticRank.IsLFunction E L) :
    AnalyticAt ℂ L 1 ∧ ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
      Module.rank ℤ E.toAffine.Point = (a : Cardinal) := by
  refine ⟨hL.1.analyticAt 1, ?_⟩
  exact (main E hE).2 L hL

/-- The same official statement supplies a compatible analytic continuation. -/
theorem officialCompatibleL_exists
    (main : OAI.NumberTheory.BSD.MainStatement)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L ∧
      AnalyticAt ℂ L 1 ∧ ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        Module.rank ℤ E.toAffine.Point = (a : Cardinal) := by
  obtain ⟨L, hL, _⟩ := (main E hE).1
  exact ⟨L, hL, officialAnalyticRankInputs main E hE L hL⟩

/-- A central-value implementation may use any L proved to satisfy the official predicate. -/
theorem officialLFunction_unique
    (main : OAI.NumberTheory.BSD.MainStatement)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    {L₁ L₂ : ℂ → ℂ}
    (h₁ : OAI.NumberTheory.EllipticRank.IsLFunction E L₁)
    (h₂ : OAI.NumberTheory.EllipticRank.IsLFunction E L₂) : L₁ = L₂ :=
  (main E hE).1.unique h₁ h₂

/-- No curve transport or alternative point-group instance is needed. -/
theorem officialPointRank_eq (E : WeierstrassCurve ℚ) :
    OAI.NumberTheory.EllipticRank.pointRank E = Module.rank ℤ E.toAffine.Point := rfl

def decideCubeSquareRationalFromOfficialStatement
    (main : OAI.NumberTheory.BSD.MainStatement)
    (n : ℚ) (hn : 0 < n) (L : ℂ → ℂ)
    (hL : OAI.NumberTheory.EllipticRank.IsLFunction
      (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)) L)
    (central : CentralValueTest L) : CubeSquareDecision n := by
  have hm : (cubeSquareIntegerInput n : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (cubeSquareIntegerInput_pos n hn)
  have hi := officialAnalyticRankInputs main
    (cubeSquareCurve (cubeSquareIntegerInput n : ℚ))
    (cubeSquareCurve_isElliptic _ hm) L hL
  exact decideCubeSquareRationalFromCentral n hn hi.1 hi.2 central

def decideTwoCubesRationalFromOfficialStatement
    (main : OAI.NumberTheory.BSD.MainStatement)
    (n : ℚ) (hn : 0 < n) (L : ℂ → ℂ)
    (hL : OAI.NumberTheory.EllipticRank.IsLFunction
      (twoCubesCurve (twoCubesIntegerInput n : ℚ)) L)
    (central : CentralValueTest L) : TwoCubesDecision n := by
  have hm : (twoCubesIntegerInput n : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (twoCubesIntegerInput_pos n hn)
  have hi := officialAnalyticRankInputs main
    (twoCubesCurve (twoCubesIntegerInput n : ℚ))
    (twoCubesCurve_isElliptic _ hm) L hL
  exact decideTwoCubesRationalFromCentral n hn hi.1 hi.2 central

#print axioms officialAnalyticRankInputs
#print axioms officialCompatibleL_exists
#print axioms officialLFunction_unique
#print axioms officialPointRank_eq
#print axioms decideCubeSquareRationalFromOfficialStatement
#print axioms decideTwoCubesRationalFromOfficialStatement
end OldestOpen.Khawwam
