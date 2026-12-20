import KhawwamIntegrated
import OAI.NumberTheory.BSD.RADCOM

/-!
Final verification target using the sharp level bound and the pinned BSD theorem.
-/
namespace OldestOpen.Khawwam.Abel
open RaceVerification

def answer26 (n : ℚ) (hn : 0<n) : Bool :=
  cubeYes (integrated26 OAI.NumberTheory.BSD.RADCOM.main n hn)

def answer27 (n : ℚ) (hn : 0<n) : Bool :=
  twoYes (integrated27 OAI.NumberTheory.BSD.RADCOM.main n hn)

theorem answer26_correct (n : ℚ) (hn : 0<n) :
    answer26 n hn = true ↔ ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^2=n :=
  cube_correct (integrated26 OAI.NumberTheory.BSD.RADCOM.main n hn)

theorem answer27_correct (n : ℚ) (hn : 0<n) :
    answer27 n hn = true ↔ ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^3=n :=
  two_correct (integrated27 OAI.NumberTheory.BSD.RADCOM.main n hn)

#check OAI.NumberTheory.BSD.RADCOM.main
#check answer26_correct
#check answer27_correct
#print axioms answer26_correct
#print axioms answer27_correct
end OldestOpen.Khawwam.Abel
