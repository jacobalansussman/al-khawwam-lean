import OldestOpen.Khawwam.CircleSubgroup

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

noncomputable def pointCurveCast {K : Type*} [Field K] [DecidableEq K]
    {W V : WeierstrassCurve.Affine K} (h : W=V) : W.Point ≃+ V.Point := by
  subst V
  exact AddEquiv.refl _

theorem pointCurveCast_some {K : Type*} [Field K] [DecidableEq K]
    {W V : WeierstrassCurve.Affine K} (he : W=V) (x y : K) (h : W.Nonsingular x y) :
    pointCurveCast he (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x y (he ▸ h) := by
  subst V
  rfl

theorem rationalCurve_baseChange_self (B : ℚ) :
    (cubeSquareCurve B).baseChange ℚ = cubeSquareCurve B := by
  ext <;> simp [WeierstrassCurve.Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,cubeSquareCurve]

theorem rationalCurve_baseChange_real (B : ℚ) :
    (cubeSquareCurve B).baseChange ℝ = realShortCurve (B : ℝ) := by
  ext <;> simp [WeierstrassCurve.Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,cubeSquareCurve,realShortCurve]

noncomputable def ratPointToReal (B : ℚ) :
    (cubeSquareCurve B).Point →+ (realShortCurve (B : ℝ)).Point :=
  (pointCurveCast (rationalCurve_baseChange_real B)).toAddMonoidHom.comp
    ((WeierstrassCurve.Affine.Point.map (W' := cubeSquareCurve B) (Algebra.ofId ℚ ℝ)).comp
      (pointCurveCast (rationalCurve_baseChange_self B).symm).toAddMonoidHom)

theorem ratPointToReal_injective (B : ℚ) : Function.Injective (ratPointToReal B) :=
  (pointCurveCast (rationalCurve_baseChange_real B)).injective.comp
    ((WeierstrassCurve.Affine.Point.map_injective (W' := cubeSquareCurve B) (Algebra.ofId ℚ ℝ)).comp
      (pointCurveCast (rationalCurve_baseChange_self B).symm).injective)

theorem ratPointToReal_chart_some (B x y : ℚ) (h : (cubeSquareCurve B).Nonsingular x y) :
    realPointYChart (B : ℝ) (ratPointToReal B (WeierstrassCurve.Affine.Point.some x y h)) =
      ((y : ℝ) : OnePoint ℝ) := by
  change realPointYChart (B : ℝ) (pointCurveCast (rationalCurve_baseChange_real B)
    (WeierstrassCurve.Affine.Point.map (W' := cubeSquareCurve B) (Algebra.ofId ℚ ℝ)
      (pointCurveCast (rationalCurve_baseChange_self B).symm
        (WeierstrassCurve.Affine.Point.some x y h)))) = _
  rw [pointCurveCast_some,WeierstrassCurve.Affine.Point.map_some,pointCurveCast_some]
  rfl

noncomputable def pointRegionOfAffine (B : ℝ) (hB : B ≠ 0) (U : Set (RealMordellLocus B)) :
    Set (realShortCurve B).Point :=
  (pointChartEquiv B hB) ⁻¹' ((fun y : ℝ => (y : OnePoint ℝ)) '' ((realLocusHomeomorph B) '' U))

theorem pointRegionOfAffine_open (B : ℝ) (hB : B ≠ 0)
    (U : Set (RealMordellLocus B)) (hU : IsOpen U) :
    letI := realPointTopology B hB
    IsOpen (pointRegionOfAffine B hB U) := by
  letI := realPointTopology B hB
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _
    ((realLocusHomeomorph B).isOpenMap U hU)).preimage
      (realPointChartHomeomorph B hB).continuous

theorem pointRegionOfAffine_nonempty (B : ℝ) (hB : B ≠ 0)
    (U : Set (RealMordellLocus B)) (hU : U.Nonempty) :
    (pointRegionOfAffine B hB U).Nonempty := by
  exact ((hU.image _).image _).preimage (pointChartEquiv B hB).surjective

theorem zero_not_mem_pointRegionOfAffine (B : ℝ) (hB : B ≠ 0)
    (U : Set (RealMordellLocus B)) : (0 : (realShortCurve B).Point) ∉ pointRegionOfAffine B hB U := by
  rintro ⟨y,hy,he⟩
  exact OnePoint.coe_ne_infty y he

theorem ratPointToReal_infiniteOrder (B : ℚ) (P : (cubeSquareCurve B).Point)
    (hP : ¬ IsOfFinAddOrder P) : ¬ IsOfFinAddOrder (ratPointToReal B P) := by
  intro h
  have ho : addOrderOf (ratPointToReal B P) = addOrderOf P :=
    addOrderOf_injective (ratPointToReal B) (ratPointToReal_injective B) P
  have hp := h.addOrderOf_pos
  rw [ho,addOrderOf_eq_zero hP] at hp
  omega

theorem rationalPoint_hits_affine_open (B : ℚ) (hB : B ≠ 0)
    (P : (cubeSquareCurve B).Point) (hP : ¬ IsOfFinAddOrder P)
    (U : Set (RealMordellLocus (B : ℝ))) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ Q : (cubeSquareCurve B).Point,
      ratPointToReal B Q ∈ pointRegionOfAffine (B : ℝ) (by exact_mod_cast hB) U := by
  let hb : (B : ℝ) ≠ 0 := by exact_mod_cast hB
  obtain ⟨n,hn⟩ := realPoint_multiple_hits_open (B : ℝ) hb
    (ratPointToReal B P) (ratPointToReal_infiniteOrder B P hP)
    (pointRegionOfAffine (B : ℝ) hb U)
    (pointRegionOfAffine_open (B : ℝ) hb U hU)
    (pointRegionOfAffine_nonempty (B : ℝ) hb U hne)
  exact ⟨n • P,by simpa only [map_zsmul] using hn⟩

noncomputable def rationalAffineToReal (B x y : ℚ)
    (h : (cubeSquareCurve B).Nonsingular x y) : RealMordellLocus (B : ℝ) :=
  ⟨((x : ℝ),(y : ℝ)),by
    have he := (cubeSquareCurve_equation B x y).mp h.1
    change (y : ℝ)^2=(x : ℝ)^3+(B : ℝ)
    exact_mod_cast he⟩

theorem ratPointToReal_mem_region_iff (B x y : ℚ) (hB : (B : ℝ) ≠ 0)
    (h : (cubeSquareCurve B).Nonsingular x y) (U : Set (RealMordellLocus (B : ℝ))) :
    ratPointToReal B (WeierstrassCurve.Affine.Point.some x y h) ∈ pointRegionOfAffine (B : ℝ) hB U ↔
      rationalAffineToReal B x y h ∈ U := by
  change pointChartEquiv (B : ℝ) hB (ratPointToReal B
    (WeierstrassCurve.Affine.Point.some x y h)) ∈
    (fun y : ℝ => (y : OnePoint ℝ)) '' ((realLocusHomeomorph (B : ℝ)) '' U) ↔ _
  rw [pointChartEquiv_apply,ratPointToReal_chart_some]
  constructor
  · rintro ⟨z,⟨p,hp,hpz⟩,hzy⟩
    have hy : (realLocusHomeomorph (B : ℝ)) p = (y : ℝ) :=
      hpz.trans (OnePoint.coe_injective hzy)
    have he : p = rationalAffineToReal B x y h :=
      (realLocusHomeomorph (B : ℝ)).injective hy
    exact he ▸ hp
  · intro hp
    exact ⟨(y : ℝ),⟨rationalAffineToReal B x y h,hp,rfl⟩,rfl⟩

theorem hasCubeSquare_of_positive_rank (n : ℚ) (hn : 0 < n)
    (hr : Module.finrank ℤ (cubeSquareCurve n).Point ≠ 0) : HasCubeSquare n := by
  obtain ⟨P,hP⟩ := exists_infiniteOrder_of_finrank_ne_zero hr
  obtain ⟨Q,hQ⟩ := rationalPoint_hits_affine_open n hn.ne' P hP
    (realCubeSquarePositive (n : ℝ)) (realCubeSquarePositive_open (n : ℝ))
    (realCubeSquarePositive_nonempty (n : ℝ) (by exact_mod_cast hn))
  cases Q with
  | zero =>
    change ratPointToReal _ 0 ∈ _ at hQ
    rw [map_zero] at hQ
    exact False.elim (zero_not_mem_pointRegionOfAffine _ _ _ hQ)
  | some x y h =>
    have hp := (ratPointToReal_mem_region_iff n x y _ h _).mp hQ
    change (x : ℝ) < 0 ∧ 0 < (y : ℝ) at hp
    have hx : x < 0 := by exact_mod_cast hp.1
    have hy : 0 < y := by exact_mod_cast hp.2
    exact (cubeSquare_iff_region n).2 ⟨⟨x,y,hx,hy,(cubeSquareCurve_equation n x y).mp h.1⟩⟩

theorem hasTwoCubes_of_positive_rank (n : ℚ) (hn : 0 < n)
    (hr : Module.finrank ℤ (twoCubesCurve n).Point ≠ 0) : HasTwoCubes n := by
  change Module.finrank ℤ (cubeSquareCurve (-432*n^2)).Point ≠ 0 at hr
  have hB : (-432*n^2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn.ne')
  let U : Set (RealMordellLocus ((-432*n^2 : ℚ) : ℝ)) :=
    {p | 0 < p.val.1 ∧ -(36*(n : ℝ)) < p.val.2 ∧ p.val.2 < 36*(n : ℝ)}
  have hc : ((-432*n^2 : ℚ) : ℝ) = -432*(n : ℝ)^2 := by push_cast; ring
  have ho : IsOpen U := by
    dsimp [U]
    rw [hc]
    exact realTwoCubesPositive_open (n : ℝ)
  have hne : U.Nonempty := by
    dsimp [U]
    rw [hc]
    exact realTwoCubesPositive_nonempty (n : ℝ) (by exact_mod_cast hn)
  obtain ⟨P,hP⟩ := exists_infiniteOrder_of_finrank_ne_zero hr
  obtain ⟨Q,hQ⟩ := rationalPoint_hits_affine_open (-432*n^2) hB P hP U ho hne
  cases Q with
  | zero =>
    change ratPointToReal _ 0 ∈ _ at hQ
    rw [map_zero] at hQ
    exact False.elim (zero_not_mem_pointRegionOfAffine _ _ _ hQ)
  | some x y h =>
    have hp := (ratPointToReal_mem_region_iff (-432*n^2) x y _ h _).mp hQ
    change 0 < (x : ℝ) ∧ -(36*(n : ℝ)) < (y : ℝ) ∧ (y : ℝ) < 36*(n : ℝ) at hp
    have hx : 0 < x := by exact_mod_cast hp.1
    have hlo : -(36*n) < y := by exact_mod_cast hp.2.1
    have hhi : y < 36*n := by exact_mod_cast hp.2.2
    have he : y^2=x^3-432*n^2 := by
      have hh := (cubeSquareCurve_equation (-432*n^2) x y).mp h.1
      nlinarith
    exact (twoCubes_iff_region n hn).2 ⟨⟨x,y,hx,hlo,hhi,he⟩⟩

/-- Executable exhaustive search, whose termination now uses the proved geometry. -/
def findCubeSquareAtPositiveRankChecked (n : ℚ) (hn : 0 < n)
    (hr : Module.finrank ℤ (cubeSquareCurve n).Point ≠ 0) : CubeSquareWitness n :=
  findCubeSquare n (hasCubeSquare_of_positive_rank n hn hr)

def findTwoCubesAtPositiveRankChecked (n : ℚ) (hn : 0 < n)
    (hr : Module.finrank ℤ (twoCubesCurve n).Point ≠ 0) : TwoCubesWitness n :=
  findTwoCubes n (hasTwoCubes_of_positive_rank n hn hr)

end OldestOpen.Khawwam
