import OAI.NumberTheory.RankCircuits.XL.North.Prime
import KhawwamCurve
import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas

namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL
open Classic
def Matches (E : WeierstrassCurve ℚ) (A : Atlas) : Prop :=
  ∀ p : Nat.Primes, (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) =
    A.poly p

end OldestOpen.Khawwam.Abel
