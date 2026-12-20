import OfficialAdapter

/-!
Proposed source-level patch for Dr. Hoot's Lean 4.34.1 backport.
This patch has NOT been Lean-compiled. All missing upstream inputs remain
explicit. In particular, this does not prove a central-value approximation
provider or verify RADCOM.main.

Replace an exact zero/nonzero central-value test by two interleaved
semidecisions: a positive rational witness and a rank-zero certificate.
-/

namespace OldestOpen.Khawwam

/-- A terminating Boolean probe at each finite stage, with one-sided
soundness and eventual success when its proposition is true. -/
structure SemiTest (P : Prop) where
  hit : ℕ → Bool
  sound : ∀ k, hit k = true → P
  complete : P → ∃ k, hit k = true

/-- The numerical provider's data depend on E, not on classical choice
of its analytically defined L-function. Proofs establish that the probe
works for every function satisfying the exact official predicate. -/
structure OfficialCentralNonzeroProbe (E : WeierstrassCurve ℚ) where
  hit : ℕ → Bool
  sound : ∀ (L : ℂ → ℂ),
    OAI.NumberTheory.EllipticRank.IsLFunction E L →
    ∀ k, hit k = true → L 1 ≠ 0
  complete : ∀ (L : ℂ → ℂ),
    OAI.NumberTheory.EllipticRank.IsLFunction E L →
    L 1 ≠ 0 → ∃ k, hit k = true

/-- Existence and selection of the compatible L occur only inside Prop.
The actual executable probe is exactly the supplied E-indexed program. -/
def rankZeroSemiTestFromOfficial
    (main : OAI.NumberTheory.BSD.MainStatement)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (probe : OfficialCentralNonzeroProbe E) :
    SemiTest (Module.finrank ℤ E.toAffine.Point = 0) where
  hit := probe.hit
  sound := by
    intro k hk
    obtain ⟨L, hL, _⟩ := (main E hE).1
    have hi := officialAnalyticRankInputs main E hE L hL
    exact (finrank_zero_iff_central_nonzero hi.1 hi.2).mpr
      (probe.sound L hL k hk)
  complete := by
    intro hz
    obtain ⟨L, hL, _⟩ := (main E hE).1
    have hi := officialAnalyticRankInputs main E hE L hL
    exact probe.complete L hL
      ((finrank_zero_iff_central_nonzero hi.1 hi.2).mp hz)

theorem officialFinitePointRank
    (main : OAI.NumberTheory.BSD.MainStatement)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ a : ℕ, Module.rank ℤ E.toAffine.Point = (a : Cardinal) := by
  obtain ⟨L, hL, _⟩ := (main E hE).1
  obtain ⟨a, _, hr⟩ := (officialAnalyticRankInputs main E hE L hL).2
  exact ⟨a, hr⟩

/-- A successful search stage always exists:
zero rank gives a certificate; nonzero rank gives a rational witness.
The two outcomes need not be mutually exclusive. -/
theorem race_has_hit {P : Prop} {W : Type*}
    (witnessAt : ℕ → Option W) (cert : SemiTest P)
    (positive : ¬ P → ∃ k, (witnessAt k).isSome = true) :
    ∃ k, (witnessAt k).isSome = true ∨ cert.hit k = true := by
  classical
  by_cases h : P
  · obtain ⟨k, hk⟩ := cert.complete h
    exact ⟨k, Or.inr hk⟩
  · obtain ⟨k, hk⟩ := positive h
    exact ⟨k, Or.inl hk⟩

/-- No runtime call to classical decidability or to comparison of complex
numbers. Nat.find uses only the finite Boolean probes. -/
def raceDecide {P : Prop} {W D : Type*}
    (witnessAt : ℕ → Option W) (cert : SemiTest P)
    (positive : ¬ P → ∃ k, (witnessAt k).isSome = true)
    (yes : W → D) (zero : P → D) : D := by
  let k := Nat.find (race_has_hit witnessAt cert positive)
  have hk : (witnessAt k).isSome = true ∨ cert.hit k = true :=
    Nat.find_spec (race_has_hit witnessAt cert positive)
  if hw : (witnessAt k).isSome = true then
    exact yes ((witnessAt k).get hw)
  else
    exact zero (cert.sound k (hk.resolve_left hw))

/-- Positive rank of the normalized curve implies a positive rational
witness for the ORIGINAL rational input, via the checked scaling lemma. -/
def decideCubeSquareRationalFromNonzeroProbe
    (main : OAI.NumberTheory.BSD.MainStatement)
    (n : ℚ) (hn : 0 < n)
    (probe : OfficialCentralNonzeroProbe
      (cubeSquareCurve (cubeSquareIntegerInput n : ℚ))) :
    CubeSquareDecision n := by
  let m := cubeSquareIntegerInput n
  have hm : 0 < (m : ℚ) := by
    exact_mod_cast cubeSquareIntegerInput_pos n hn
  have hE := cubeSquareCurve_isElliptic (m : ℚ) hm.ne'
  let cert := rankZeroSemiTestFromOfficial main (cubeSquareCurve (m : ℚ)) hE probe
  have hf := officialFinitePointRank main (cubeSquareCurve (m : ℚ)) hE
  exact raceDecide (cubeSquareAt n) cert
    (fun hr => cubeSquare_has_success n
      ((cubeSquare_iff_integerInput n).mpr
        (hasCubeSquare_of_positive_rank (m : ℚ) hm hr)))
    CubeSquareDecision.yes
    (fun hz => decideCubeSquareRationalGivenTorsionHeight n hn
      (torsion_of_finrank_zero_of_finite_rank hf hz))

def decideTwoCubesRationalFromNonzeroProbe
    (main : OAI.NumberTheory.BSD.MainStatement)
    (n : ℚ) (hn : 0 < n)
    (probe : OfficialCentralNonzeroProbe
      (twoCubesCurve (twoCubesIntegerInput n : ℚ))) :
    TwoCubesDecision n := by
  let m := twoCubesIntegerInput n
  have hm : 0 < (m : ℚ) := by
    exact_mod_cast twoCubesIntegerInput_pos n hn
  have hE := twoCubesCurve_isElliptic (m : ℚ) hm.ne'
  let cert := rankZeroSemiTestFromOfficial main (twoCubesCurve (m : ℚ)) hE probe
  have hf := officialFinitePointRank main (twoCubesCurve (m : ℚ)) hE
  refine raceDecide (twoCubesAt n) cert
    (fun hr => twoCubes_has_success n
      ((twoCubes_iff_integerInput n).mpr
        (hasTwoCubes_of_positive_rank (m : ℚ) hm hr)))
    TwoCubesDecision.yes ?_
  intro hz
  apply decideTwoCubesRationalGivenTorsionHeight n hn
  have ht := torsion_of_finrank_zero_of_finite_rank hf hz
  have hc : cubeSquareCurve ((-432 * m ^ 2 : ℤ) : ℚ) =
      twoCubesCurve (m : ℚ) := by
    simp [cubeSquareCurve, twoCubesCurve]
  change AllMordellPointsTorsion (-432 * m ^ 2)
  unfold AllMordellPointsTorsion
  rw [hc]
  exact ht

#print axioms race_has_hit
#print axioms raceDecide
#print axioms rankZeroSemiTestFromOfficial
#print axioms decideCubeSquareRationalFromNonzeroProbe
#print axioms decideTwoCubesRationalFromNonzeroProbe

end OldestOpen.Khawwam
