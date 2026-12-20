import OldestOpen.Khawwam.ProjectiveMordellHeight
import Mathlib.Data.Rat.Sqrt

namespace OldestOpen.Khawwam

/-- Rat.sqrt uses integer/natural sqrt of the reduced numerator and denominator. -/
def rationalSquareTest (q : ℚ) : Bool := decide ((Rat.sqrt q)^2=q)

theorem rationalSquareTest_correct (q : ℚ) :
    rationalSquareTest q = true ↔ ∃ y : ℚ, y^2=q := by
  simpa only [rationalSquareTest,decide_eq_true_eq,pow_two] using (Rat.exists_mul_self q).symm

def rationalSquareRoots (q : ℚ) : Finset ℚ :=
  if (Rat.sqrt q)^2=q then {Rat.sqrt q,-Rat.sqrt q} else ∅

theorem mem_rationalSquareRoots (q y : ℚ) : y ∈ rationalSquareRoots q ↔ y^2=q := by
  by_cases h : (Rat.sqrt q)^2=q
  · simp only [rationalSquareRoots,ite_eq_left h,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> nlinarith
    · intro hy
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans h.symm)
  · simp [rationalSquareRoots,h]
    intro hy
    apply h
    exact (by simpa only [pow_two] using (Rat.exists_mul_self q).mp ⟨y,by simpa only [pow_two] using hy⟩)

def boundedRationalX (N : ℕ) : Finset ℚ :=
  ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product (Finset.Icc 1 N)).image
    (fun p : ℤ × ℕ => (p.1 : ℚ)/(p.2 : ℚ))

theorem mem_boundedRationalX_of_height (N : ℕ) (x : ℚ)
    (hn : x.num.natAbs ≤ N) (hd : x.den ≤ N) : x ∈ boundedRationalX N := by
  have ha : |x.num| ≤ (N : ℤ) := by
    have hh : (x.num.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
    simpa only [Int.natCast_natAbs] using hh
  exact Finset.mem_image.mpr ⟨(x.num,x.den),Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp ha),Finset.mem_Icc.mpr ⟨x.pos,hd⟩⟩,x.num_div_den⟩

def boundedRationalMordellPoints (B : ℤ) (N : ℕ) : Finset (ℚ × ℚ) :=
  (boundedRationalX N).biUnion fun x =>
    (rationalSquareRoots (x^3+(B : ℚ))).image fun y => (x,y)

theorem mem_boundedRationalMordellPoints (B : ℤ) (N : ℕ) (x y : ℚ) :
    (x,y) ∈ boundedRationalMordellPoints B N ↔
      x ∈ boundedRationalX N ∧ y^2=x^3+(B : ℚ) := by
  simp only [boundedRationalMordellPoints,Finset.mem_biUnion,Finset.mem_image,
    mem_rationalSquareRoots,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,hax,hby⟩
    subst a
    subst b
    exact ⟨ha,hb⟩
  · rintro ⟨hx,he⟩
    exact ⟨x,hx,y,he,rfl,rfl⟩

def heightBoundedMordellPoints (B : ℤ) : Finset (ℚ × ℚ) :=
  boundedRationalMordellPoints B (mordellTorsionHeightBound B)

theorem rational_point_in_heightBoundedMordellPoints (B : ℤ) (hB : B ≠ 0)
    (hT : AllMordellPointsTorsion B) (x y : ℚ) (he : y^2=x^3+(B : ℚ)) :
    (x,y) ∈ heightBoundedMordellPoints B := by
  letI := cubeSquareCurve_isElliptic (B : ℚ) (by exact_mod_cast hB)
  have hns : (cubeSquareCurve (B : ℚ)).Nonsingular x y :=
    (cubeSquareCurve (B : ℚ)).equation_iff_nonsingular.mp ((cubeSquareCurve_equation _ _ _).mpr he)
  have hb := rationalMordell_torsion_x_bounds B hB x y hns (hT (.some x y hns))
  exact (mem_boundedRationalMordellPoints B _ x y).mpr
    ⟨mem_boundedRationalX_of_height _ x hb.1 hb.2,he⟩

end OldestOpen.Khawwam
