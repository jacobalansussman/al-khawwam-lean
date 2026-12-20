import KhawwamProposition
import KhawwamNewform

/-! Discharge the exact open input from the Abel package. -/
namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.RankCircuits.XL.Classic

theorem bounded_from_orbit [Sys.Euler]
    {B : ℤ} (hn : B ≠ 0) {A : Atlas} (hm : Matches (mordell B ℚ) A)
    (ha : A.Pervasive) (hs : A.Strong) :
    ∃ N, N ≤ broadBound B ∧ A.StrongAt N :=
  exists_bounded_atlas (.inl prop21_for_mordell) hn hm ha hs

#check prop21_for_mordell
#print axioms prop21_for_mordell
#print axioms bounded_from_orbit
end OldestOpen.Khawwam.Abel
