import KhawwamRoute
import RaceVerification

/-! Both correctness statements prior to substituting the BSD and modularity
proofs. This layer uses only the Atlas properties supplied by the upstream
modularity construction and the compatibility instance Sys.Euler. -/
namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL
open Classic RaceVerification

def AtlasInput : Prop := ∀ B : ℤ, B ≠ 0 →
  ∃ A : Atlas, Matches (mordell B ℚ) A ∧ A.Pervasive ∧ A.Strong

variable [Sys.Euler] (main : OAI.NumberTheory.BSD.MainStatement) (atlas : AtlasInput)

include main atlas in
theorem valid_from_atlas (B : ℤ) (hn : B ≠ 0) :
    Valid B (broadBound B) (mordell B ℚ) := by
  letI : (mordell B ℚ).IsElliptic :=
    cubeSquareCurve_isElliptic (B:ℚ) (by exact_mod_cast hn)
  obtain ⟨A,hm,ha,hs⟩ := atlas B hn
  obtain ⟨N,hD,hN⟩ := bounded_from_orbit hn hm ha hs
  exact valid_of_atlas main (by infer_instance) (all_local B hn) hm hD hN

def via26 (n : ℚ) (hn : 0<n) : CubeSquareDecision n :=
  run26 main n hn (broadBound (b26 n))
    (valid_from_atlas main atlas (b26 n) (cubeSquareIntegerInput_pos n hn).ne')

def via27 (n : ℚ) (hn : 0<n) : TwoCubesDecision n := by
  have hb : b27 n ≠ 0 := mul_ne_zero (by norm_num)
    (pow_ne_zero _ (twoCubesIntegerInput_pos n hn).ne')
  have he : mordell (b27 n) ℚ = twoCubesCurve (twoCubesIntegerInput n:ℚ) := by
    simp [mordell,b27,twoCubesCurve]
  apply run27 main n hn (broadBound (b27 n))
  rw [← he]
  exact valid_from_atlas main atlas _ hb

theorem via26_correct (n : ℚ) (hn : 0<n) :
    cubeYes (via26 main atlas n hn) = true ↔ ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^2=n :=
  cube_correct _

theorem via27_correct (n : ℚ) (hn : 0<n) :
    twoYes (via27 main atlas n hn) = true ↔ ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^3=n :=
  two_correct _

#check via26_correct
#check via27_correct
#print axioms valid_from_atlas
#print axioms via26_correct
#print axioms via27_correct
end OldestOpen.Khawwam.Abel
