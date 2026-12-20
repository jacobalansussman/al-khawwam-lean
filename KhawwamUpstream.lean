import KhawwamAtlas
import OAI.NumberTheory.RankCircuits.LT.Coda

/-! Load the heavy modularity theorem separately. Keep BSD an explicit proof
argument until a built RADCOM is actually available. -/
namespace OldestOpen.Khawwam.Abel

theorem valid_of_local_level (main : OAI.NumberTheory.BSD.MainStatement)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic) {B : ℤ} {D : ℕ}
    (hl : LocalMatch B E) (hb : BoundedLevel E D) : Valid B D E := by
  obtain ⟨A, hA, hm⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E hE
  obtain ⟨N, hD, hN⟩ := hb A hm hA
  exact valid_of_atlas main hE hl hm hD hN

/-- Keeping the two obligations curve-specific allows tests for individual inputs. -/
def solve26 (main : OAI.NumberTheory.BSD.MainStatement) (n : ℚ) (hn : 0 < n)
    (D : ℕ)
    (hl : LocalMatch (b26 n) (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)))
    (hb : BoundedLevel (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)) D) :
    CubeSquareDecision n := by
  have hp : 0 < (cubeSquareIntegerInput n : ℚ) := by
    exact_mod_cast cubeSquareIntegerInput_pos n hn
  exact run26 main n hn D (valid_of_local_level main
    (cubeSquareCurve_isElliptic _ hp.ne') hl hb)

def solve27 (main : OAI.NumberTheory.BSD.MainStatement) (n : ℚ) (hn : 0 < n)
    (D : ℕ)
    (hl : LocalMatch (b27 n) (twoCubesCurve (twoCubesIntegerInput n : ℚ)))
    (hb : BoundedLevel (twoCubesCurve (twoCubesIntegerInput n : ℚ)) D) :
    TwoCubesDecision n := by
  have hp : 0 < (twoCubesIntegerInput n : ℚ) := by
    exact_mod_cast twoCubesIntegerInput_pos n hn
  exact run27 main n hn D (valid_of_local_level main
    (twoCubesCurve_isElliptic _ hp.ne') hl hb)

#print axioms valid_of_local_level
#print axioms solve26
#print axioms solve27
end OldestOpen.Khawwam.Abel
