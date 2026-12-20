import KhawwamFactors
import GoodPrimeFactors
namespace OldestOpen.Khawwam.Abel

/-- Independent comparison at B=1 using Dr. Hoot's compiled good-prime proof. -/
theorem all_local_one_checked_route : LocalMatch 1 (KhawwamConcreteLocal.E ℚ) := by
  apply match_one_of_large
  rintro ⟨p,hp⟩ h
  change 3 < p at h
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  have hmod : (1:ℤ) % (p:ℤ) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by decide) (by omega)]
    decide
  have he := trace_good_odd 1 p h2 h3 hmod
  have hc : KhawwamGoodFactors.countOne p = affineCount 1 p + 1 := by
    simp [KhawwamGoodFactors.countOne,affineCount,hp.ne_zero,finiteCount,
      Fintype.card_subtype]
  change ((KhawwamConcreteLocal.E ℚ).baseChange (Padic p)).localPolynomial
    (PadicInt p) = expectedPoly 1 p
  rw [KhawwamGoodFactors.concrete_good p h2 h3, hc, expectedPoly,
    show core 1 = 1 by decide, he.1, he.2]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]

#print axioms all_local_one_checked_route
end OldestOpen.Khawwam.Abel
