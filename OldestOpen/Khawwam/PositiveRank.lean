import OldestOpen.Khawwam.RankZeroSearch
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace OldestOpen.Khawwam

/-- Affine real locus with its subspace topology. Identification with the
projective point group and its circle topology is not supplied here. -/
abbrev RealMordellLocus (B : ℝ) := {p : ℝ × ℝ // p.2 ^ 2 = p.1 ^ 3 + B}

def realCubeSquarePositive (n : ℝ) : Set (RealMordellLocus n) :=
  {p | p.val.1 < 0 ∧ 0 < p.val.2}

def realTwoCubesPositive (n : ℝ) : Set (RealMordellLocus (-432 * n ^ 2)) :=
  {p | 0 < p.val.1 ∧ -(36 * n) < p.val.2 ∧ p.val.2 < 36 * n}

theorem realCubeSquarePositive_open (n : ℝ) : IsOpen (realCubeSquarePositive n) := by
  have hx : Continuous (fun p : RealMordellLocus n => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : RealMordellLocus n => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have h0 : Continuous (fun _ : RealMordellLocus n => (0 : ℝ)) := continuous_const
  exact (isOpen_lt hx h0).inter (isOpen_lt h0 hy)

theorem realTwoCubesPositive_open (n : ℝ) : IsOpen (realTwoCubesPositive n) := by
  have hx : Continuous (fun p : RealMordellLocus (-432 * n ^ 2) => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : RealMordellLocus (-432 * n ^ 2) => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have h0 : Continuous (fun _ : RealMordellLocus (-432 * n ^ 2) => (0 : ℝ)) := continuous_const
  have hlo : Continuous (fun _ : RealMordellLocus (-432 * n ^ 2) => -(36 * n)) := continuous_const
  have hhi : Continuous (fun _ : RealMordellLocus (-432 * n ^ 2) => 36 * n) := continuous_const
  exact (isOpen_lt h0 hx).inter ((isOpen_lt hlo hy).inter (isOpen_lt hy hhi))

theorem realCubeSquarePositive_nonempty (n : ℝ) (hn : 0 < n) :
    (realCubeSquarePositive n).Nonempty := by
  let t : ℝ := (n / 2) ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t ^ 3 = n / 2 := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨⟨(-t, Real.sqrt (n / 2)), ?_⟩, ?_⟩
  · dsimp
    rw [Real.sq_sqrt (by positivity), neg_pow, ht3]
    norm_num
    ring
  · exact ⟨neg_neg_of_pos ht, Real.sqrt_pos.mpr (by positivity)⟩

theorem realTwoCubesPositive_nonempty (n : ℝ) (hn : 0 < n) :
    (realTwoCubesPositive n).Nonempty := by
  let t : ℝ := (432 * n ^ 2) ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : t ^ 3 = 432 * n ^ 2 := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  refine ⟨⟨(t, 0), ?_⟩, ?_⟩
  · dsimp
    rw [ht3]
    ring
  · exact ⟨ht, by linarith, by linarith⟩

/-- An explicit geometric input, not a constructed uniformisation. Only the
one-way positive-region implication is required. -/
structure CircleRegionCertificate (G : Type*) [AddCommGroup G] (region : G → Prop) where
  map : G →+ AddCircle (1 : ℝ)
  injective : Function.Injective map
  target : Set (AddCircle (1 : ℝ))
  isOpen : IsOpen target
  nonempty : target.Nonempty
  sound : ∀ P, map P ∈ target → region P

theorem moduleIsTorsion_of_allFiniteOrder {G : Type*} [AddCommGroup G]
    (h : ∀ P : G, IsOfFinAddOrder P) : Module.IsTorsion ℤ G := by
  intro P
  obtain ⟨a, ha, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp (h P)
  exact ⟨⟨a, by simpa using ha⟩, he⟩

theorem exists_infiniteOrder_of_rank_ne_zero {G : Type*} [AddCommGroup G]
    (hr : Module.rank ℤ G ≠ 0) : ∃ P : G, ¬ IsOfFinAddOrder P := by
  by_contra! h
  exact hr (moduleIsTorsion_of_allFiniteOrder h).rank_eq_zero

/-- Nonzero finrank suffices in this direction without finite generation. -/
theorem exists_infiniteOrder_of_finrank_ne_zero {G : Type*} [AddCommGroup G]
    (hr : Module.finrank ℤ G ≠ 0) : ∃ P : G, ¬ IsOfFinAddOrder P := by
  by_contra! h
  exact hr (moduleIsTorsion_of_allFiniteOrder h).finrank_eq_zero

theorem CircleRegionCertificate.reachable {G : Type*} [AddCommGroup G]
    {region : G → Prop} (c : CircleRegionCertificate G region)
    (P : G) (hP : ¬ IsOfFinAddOrder P) : ∃ Q : G, region Q := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have ho : addOrderOf (c.map P) = 0 := by
    rw [addOrderOf_injective c.map c.injective]
    exact addOrderOf_eq_zero hP
  have hd := AddCircle.denseRange_zsmul_iff.mpr ho
  obtain ⟨k, hk⟩ := hd.exists_mem_open c.isOpen c.nonempty
  refine ⟨k • P, c.sound _ ?_⟩
  simpa only [map_zsmul] using hk

def CubeSquarePointRegion (n : ℚ) (P : (cubeSquareCurve n).Point) : Prop :=
  ∃ r : CubeSquareRegion n, ∃ h : (cubeSquareCurve n).Nonsingular r.X r.Y,
    P = WeierstrassCurve.Affine.Point.some r.X r.Y h

def TwoCubesPointRegion (n : ℚ) (P : (twoCubesCurve n).Point) : Prop :=
  ∃ r : TwoCubesRegion n, ∃ h : (twoCubesCurve n).Nonsingular r.X r.Y,
    P = WeierstrassCurve.Affine.Point.some r.X r.Y h

theorem hasCubeSquare_of_finrank_ne_zero (n : ℚ)
    (geometry : CircleRegionCertificate (cubeSquareCurve n).Point (CubeSquarePointRegion n))
    (hr : Module.finrank ℤ (cubeSquareCurve n).Point ≠ 0) : HasCubeSquare n := by
  obtain ⟨P, hP⟩ := exists_infiniteOrder_of_finrank_ne_zero hr
  obtain ⟨Q, r, h, he⟩ := geometry.reachable P hP
  exact (cubeSquare_iff_region n).2 ⟨r⟩

theorem hasTwoCubes_of_finrank_ne_zero (n : ℚ) (hn : 0 < n)
    (geometry : CircleRegionCertificate (twoCubesCurve n).Point (TwoCubesPointRegion n))
    (hr : Module.finrank ℤ (twoCubesCurve n).Point ≠ 0) : HasTwoCubes n := by
  obtain ⟨P, hP⟩ := exists_infiniteOrder_of_finrank_ne_zero hr
  obtain ⟨Q, r, h, he⟩ := geometry.reachable P hP
  exact (twoCubes_iff_region n hn).2 ⟨r⟩

/-- Executable witness extraction; geometry and nonzero rank are explicit proofs. -/
def findCubeSquareAtPositiveRank (n : ℚ)
    (geometry : CircleRegionCertificate (cubeSquareCurve n).Point (CubeSquarePointRegion n))
    (hr : Module.finrank ℤ (cubeSquareCurve n).Point ≠ 0) : CubeSquareWitness n :=
  findCubeSquare n (hasCubeSquare_of_finrank_ne_zero n geometry hr)

def findTwoCubesAtPositiveRank (n : ℚ) (hn : 0 < n)
    (geometry : CircleRegionCertificate (twoCubesCurve n).Point (TwoCubesPointRegion n))
    (hr : Module.finrank ℤ (twoCubesCurve n).Point ≠ 0) : TwoCubesWitness n :=
  findTwoCubes n (hasTwoCubes_of_finrank_ne_zero n hn geometry hr)

/-- A finite-cardinal-rank witness suffices for the zero-finrank direction;
finite generation is one sufficient but stronger way to provide this. -/
theorem torsion_of_finrank_zero_of_finite_rank {G : Type*} [AddCommGroup G]
    (hfinite : ∃ a : ℕ, Module.rank ℤ G = (a : Cardinal))
    (hzero : Module.finrank ℤ G = 0) : ∀ P : G, IsOfFinAddOrder P := by
  obtain ⟨a, ha⟩ := hfinite
  have hf := Module.finrank_eq_of_rank_eq ha
  have ha0 : a = 0 := by omega
  have hr : Module.rank ℤ G = 0 := by simpa [ha0] using ha
  exact fun P => isOfFinAddOrder_of_moduleIsTorsion
    ((Module.rank_eq_zero_iff_isTorsion (R := ℤ)).mp hr) P

/-- Executable provider contract. No implementation is supplied. `isZero=true`
means algebraic rank zero; central L-value zero would have the opposite polarity. -/
structure RankZeroTest (G : Type*) [AddCommGroup G] where
  isZero : Bool
  correct : isZero = true ↔ Module.finrank ℤ G = 0

/-- Contract for an exact terminating central-value test, still unimplemented. -/
structure CentralValueTest (L : ℂ → ℂ) where
  isNonzero : Bool
  correct : isNonzero = true ↔ L 1 ≠ 0

/-- Matches the finite-natural analytic/cardinal rank data exposed by RADCOM.main.
This is a generic checked adapter, not an import or verification of RADCOM. -/
theorem finrank_zero_iff_central_nonzero {G : Type*} [AddCommGroup G]
    {L : ℂ → ℂ} (analytic : AnalyticAt ℂ L 1)
    (bsd : ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
      Module.rank ℤ G = (a : Cardinal)) : Module.finrank ℤ G = 0 ↔ L 1 ≠ 0 := by
  obtain ⟨a, ha, hr⟩ := bsd
  have hf := Module.finrank_eq_of_rank_eq hr
  rw [hf]
  have hh := analytic.analyticOrderAt_eq_zero
  rw [ha] at hh
  simpa only [Nat.cast_eq_zero] using hh

def rankZeroTestOfCentralValue {G : Type*} [AddCommGroup G]
    {L : ℂ → ℂ} (analytic : AnalyticAt ℂ L 1)
    (bsd : ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
      Module.rank ℤ G = (a : Cardinal)) (central : CentralValueTest L) : RankZeroTest G :=
  ⟨central.isNonzero, central.correct.trans (finrank_zero_iff_central_nonzero analytic bsd).symm⟩

/-- A conditional driver, not a provider or an unconditional decision theorem. -/
def decideCubeSquareWithProviders (m : ℤ) (hm : 0 < m)
    (rankTest : RankZeroTest (cubeSquareCurve (m : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ (cubeSquareCurve (m : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz m)
    (geometry : CircleRegionCertificate (cubeSquareCurve (m : ℚ)).Point
      (CubeSquarePointRegion (m : ℚ))) : CubeSquareDecision (m : ℚ) :=
  if hz : rankTest.isZero = true then
    decideCubeSquareGivenTorsion m hm hNL
      (torsion_of_finrank_zero_of_finite_rank finiteRank (rankTest.correct.mp hz))
  else
    .yes (findCubeSquareAtPositiveRank (m : ℚ) geometry
      (fun h => hz (rankTest.correct.mpr h)))

def decideTwoCubesWithProviders (m : ℤ) (hm : 0 < m)
    (rankTest : RankZeroTest (twoCubesCurve (m : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ (twoCubesCurve (m : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz (-432 * m ^ 2))
    (geometry : CircleRegionCertificate (twoCubesCurve (m : ℚ)).Point
      (TwoCubesPointRegion (m : ℚ))) : TwoCubesDecision (m : ℚ) := by
  if hz : rankTest.isZero = true then
    apply decideTwoCubesGivenTorsion m hm hNL
    have ht := torsion_of_finrank_zero_of_finite_rank finiteRank (rankTest.correct.mp hz)
    have hc : cubeSquareCurve ((-432 * m ^ 2 : ℤ) : ℚ) = twoCubesCurve (m : ℚ) := by
      simp [cubeSquareCurve, twoCubesCurve]
    unfold AllMordellPointsTorsion
    rw [hc]
    exact ht
  else
    exact .yes (findTwoCubesAtPositiveRank (m : ℚ) (by exact_mod_cast hm) geometry
      (fun h => hz (rankTest.correct.mpr h)))

def decideCubeSquareRationalWithProviders (n : ℚ) (hn : 0 < n)
    (rankTest : RankZeroTest (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ
      (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz (cubeSquareIntegerInput n))
    (geometry : CircleRegionCertificate (cubeSquareCurve (cubeSquareIntegerInput n : ℚ)).Point
      (CubeSquarePointRegion (cubeSquareIntegerInput n : ℚ))) : CubeSquareDecision n :=
  match decideCubeSquareWithProviders (cubeSquareIntegerInput n)
      (cubeSquareIntegerInput_pos n hn) rankTest finiteRank hNL geometry with
  | .yes w => by
      have w' : CubeSquareWitness (n * (n.den : ℚ) ^ 6) := by
        simpa only [cubeSquare_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((cubeSquare_iff_integerInput n).1 hs)

def decideTwoCubesRationalWithProviders (n : ℚ) (hn : 0 < n)
    (rankTest : RankZeroTest (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point)
    (finiteRank : ∃ a : ℕ, Module.rank ℤ
      (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point = (a : Cardinal))
    (hNL : MordellNagellLutz (-432 * (twoCubesIntegerInput n) ^ 2))
    (geometry : CircleRegionCertificate (twoCubesCurve (twoCubesIntegerInput n : ℚ)).Point
      (TwoCubesPointRegion (twoCubesIntegerInput n : ℚ))) : TwoCubesDecision n :=
  match decideTwoCubesWithProviders (twoCubesIntegerInput n)
      (twoCubesIntegerInput_pos n hn) rankTest finiteRank hNL geometry with
  | .yes w => by
      have w' : TwoCubesWitness (n * (n.den : ℚ) ^ 3) := by
        simpa only [twoCubes_input_scale] using w
      exact .yes (w'.unscale (by exact_mod_cast n.pos))
  | .no h => .no fun hs => h ((twoCubes_iff_integerInput n).1 hs)

end OldestOpen.Khawwam
