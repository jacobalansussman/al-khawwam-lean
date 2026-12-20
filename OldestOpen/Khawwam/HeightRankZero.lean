import OldestOpen.Khawwam.RationalPointEnumeration

namespace OldestOpen.Khawwam

def heightCubeSquareCandidates (m : ℤ) : Finset (ℚ × ℚ) :=
  (heightBoundedMordellPoints m).filter fun p => p.1 < 0 ∧ 0 < p.2

def heightTwoCubesCandidates (m : ℤ) : Finset (ℚ × ℚ) :=
  (heightBoundedMordellPoints (-432*m^2)).filter
    fun p => 0 < p.1 ∧ -(36*(m : ℚ)) < p.2 ∧ p.2 < 36*(m : ℚ)

def heightCubeSquareCandidateWitness (m : ℤ) (p : ℚ × ℚ)
    (hp : p ∈ heightCubeSquareCandidates m) : CubeSquareWitness (m : ℚ) := by
  obtain ⟨hmem,hx,hy⟩ := Finset.mem_filter.mp hp
  have he := ((mem_boundedRationalMordellPoints m _ p.1 p.2).mp hmem).2
  exact CubeSquareRegion.toWitness ⟨p.1,p.2,hx,hy,he⟩

def heightTwoCubesCandidateWitness (m : ℤ) (p : ℚ × ℚ)
    (hp : p ∈ heightTwoCubesCandidates m) : TwoCubesWitness (m : ℚ) := by
  obtain ⟨hmem,hx,hlo,hhi⟩ := Finset.mem_filter.mp hp
  have he := ((mem_boundedRationalMordellPoints (-432*m^2) _ p.1 p.2).mp hmem).2
  have he' : p.2^2=p.1^3-432*(m : ℚ)^2 := by push_cast at he; nlinarith [he]
  exact TwoCubesRegion.toWitness ⟨p.1,p.2,hx,hlo,hhi,he'⟩

theorem heightCubeSquare_candidates_complete (m : ℤ) (hm : 0 < m)
    (hT : AllMordellPointsTorsion m) :
    HasCubeSquare (m : ℚ) ↔ (heightCubeSquareCandidates m).Nonempty := by
  constructor
  · intro hs
    obtain ⟨p⟩ := (cubeSquare_iff_region (m : ℚ)).mp hs
    have hp := rational_point_in_heightBoundedMordellPoints m hm.ne' hT p.X p.Y p.equation
    exact ⟨(p.X,p.Y),Finset.mem_filter.mpr ⟨hp,p.X_neg,p.Y_pos⟩⟩
  · rintro ⟨p,hp⟩
    let w := heightCubeSquareCandidateWitness m p hp
    exact ⟨w.x,w.y,w.x_pos,w.y_pos,w.equation⟩

theorem heightTwoCubes_candidates_complete (m : ℤ) (hm : 0 < m)
    (hT : AllMordellPointsTorsion (-432*m^2)) :
    HasTwoCubes (m : ℚ) ↔ (heightTwoCubesCandidates m).Nonempty := by
  constructor
  · intro hs
    obtain ⟨p⟩ := (twoCubes_iff_region (m : ℚ) (by exact_mod_cast hm)).mp hs
    have hB : (-432*m^2 : ℤ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm.ne')
    have he : p.Y^2=p.X^3+((-432*m^2 : ℤ) : ℚ) := by push_cast; nlinarith [p.equation]
    have hp := rational_point_in_heightBoundedMordellPoints (-432*m^2) hB hT p.X p.Y he
    exact ⟨(p.X,p.Y),Finset.mem_filter.mpr ⟨hp,p.X_pos,p.lower,p.upper⟩⟩
  · rintro ⟨p,hp⟩
    let w := heightTwoCubesCandidateWitness m p hp
    exact ⟨w.x,w.y,w.x_pos,w.y_pos,w.equation⟩

/-- Select an actual finite candidate using its computable encoding order. -/
def firstRationalCandidate (s : Finset (ℚ × ℚ)) (hs : s.Nonempty) : {p // p ∈ s} := by
  letI : LinearOrder (ℚ × ℚ) := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact ⟨s.min' hs,Finset.min'_mem s hs⟩

/-- Finite yes/no test with witness extraction directly from the finite candidates. -/
def decideCubeSquareGivenTorsionHeight (m : ℤ) (hm : 0 < m)
    (hT : AllMordellPointsTorsion m) : CubeSquareDecision (m : ℚ) :=
  if h : (heightCubeSquareCandidates m).Nonempty then
    .yes (heightCubeSquareCandidateWitness m (firstRationalCandidate _ h).val
      (firstRationalCandidate _ h).property)
  else .no fun hs => h ((heightCubeSquare_candidates_complete m hm hT).mp hs)

def decideTwoCubesGivenTorsionHeight (m : ℤ) (hm : 0 < m)
    (hT : AllMordellPointsTorsion (-432*m^2)) : TwoCubesDecision (m : ℚ) :=
  if h : (heightTwoCubesCandidates m).Nonempty then
    .yes (heightTwoCubesCandidateWitness m (firstRationalCandidate _ h).val
      (firstRationalCandidate _ h).property)
  else .no fun hs => h ((heightTwoCubes_candidates_complete m hm hT).mp hs)

def decideCubeSquareAtRankZeroChecked (m : ℤ) (hm : 0 < m)
    (hr : Module.rank ℤ (cubeSquareCurve (m : ℚ)).Point = 0) : CubeSquareDecision (m : ℚ) :=
  decideCubeSquareGivenTorsionHeight m hm (allMordellPointsTorsion_of_rank_zero m hr)

def decideTwoCubesAtRankZeroChecked (m : ℤ) (hm : 0 < m)
    (hr : Module.rank ℤ (cubeSquareCurve ((-432*m^2 : ℤ) : ℚ)).Point = 0) :
    TwoCubesDecision (m : ℚ) :=
  decideTwoCubesGivenTorsionHeight m hm (allMordellPointsTorsion_of_rank_zero (-432*m^2) hr)

end OldestOpen.Khawwam
