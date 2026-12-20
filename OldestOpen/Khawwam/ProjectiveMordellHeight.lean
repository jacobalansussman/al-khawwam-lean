import OldestOpen.Khawwam.EffectiveMordellHeight

open Height
namespace OldestOpen.Khawwam

theorem intPair_mulHeight_coprime (a b : ℤ) (hcop : IsCoprime a b) :
    mulHeight ![(a : ℚ),(b : ℚ)] = ((max |a| |b| : ℤ) : ℝ) := by
  have hg : (Finset.univ : Finset (Fin 2)).gcd ![a,b] = 1 := by
    simp only [Finset.univ_fin2,Finset.gcd_insert,Finset.gcd_singleton]
    change gcd a (normalize b) = (1 : ℤ)
    rw [(normalize_associated b).gcd_eq_right a,← Int.coe_gcd]
    exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hcop
  have ht := Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg
  have hv : (Int.cast ∘ ![a,b]) = (![(a : ℚ),(b : ℚ)] : Fin 2 → ℚ) := by
    ext i; fin_cases i <;> rfl
  have hs : (⨆ i : Fin 2, |![a,b] i|) = max |a| |b| := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · apply max_le
      · exact Finite.le_ciSup_of_le 0 (by rfl)
      · exact Finite.le_ciSup_of_le 1 (by rfl)
  rw [hv,hs] at ht
  exact ht

theorem intPair_mulHeight_normalized (a b : ℤ) (hg : (Int.gcd a b : ℤ) ≠ 0) :
    mulHeight ![(a : ℚ),(b : ℚ)] =
      ((max |a / (Int.gcd a b : ℤ)| |b / (Int.gcd a b : ℤ)| : ℤ) : ℝ) := by
  let g : ℤ := Int.gcd a b
  have hcop : IsCoprime (a/g) (b/g) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    exact Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero (by exact_mod_cast hg))
  have hv : ![(a : ℚ),(b : ℚ)] =
      (g : ℚ) • ![((a/g : ℤ) : ℚ),((b/g : ℤ) : ℚ)] := by
    ext i
    fin_cases i
    · change (a : ℚ) = (g : ℚ)*((a/g : ℤ) : ℚ)
      have hh : a=g*(a/g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
      exact_mod_cast hh
    · change (b : ℚ) = (g : ℚ)*((b/g : ℤ) : ℚ)
      have hh : b=g*(b/g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
      exact_mod_cast hh
  have hg' : g ≠ 0 := hg
  rw [hv,mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hg')]
  exact intPair_mulHeight_coprime _ _ hcop

theorem mordellDup_mulHeight_bound (B x z : ℤ) (hB : B ≠ 0) (hcop : IsCoprime x z) :
    (mulHeight ![(x : ℚ),(z : ℚ)])^4 ≤ (mordellHeightConstant B : ℝ) *
      mulHeight ![((mordellDupX B x z : ℤ) : ℚ),((mordellDupZ B x z : ℤ) : ℚ)] := by
  rw [intPair_mulHeight_coprime x z hcop,
    intPair_mulHeight_normalized _ _ (ne_of_gt (mordellDup_gcd_pos B x z hB hcop))]
  exact_mod_cast mordellDup_normalized_height_bound B x z hB hcop

theorem rationalMordell_double_mulHeight (B x y : ℚ)
    (h : (cubeSquareCurve B).Nonsingular x y) :
    mulHeight (WeierstrassCurve.Affine.Point.some x y h +
      WeierstrassCurve.Affine.Point.some x y h).xRep =
      mulHeight ![mordellDupX B x 1,mordellDupZ B x 1] := by
  by_cases hy : y=0
  · rw [rationalMordell_xRep_double_yzero B x y h hy]
    have he := (cubeSquareCurve_equation B x y).mp h.1
    have hz : x^3+B=0 := by rw [hy] at he; nlinarith
    have hc : mordellDupZ B x 1=0 := by simp [mordellDupZ,hz]
    rw [hc,← mulHeight₁_div_eq_mulHeight,← mulHeight₁_div_eq_mulHeight]
    simp
  · rw [rationalMordell_xRep_double_yne B x y h hy,
      ← mulHeight₁_eq_mulHeight,mulHeight₁_div_eq_mulHeight]

theorem rationalMordell_dup_height_normalization (B : ℤ) (q : ℚ) :
    mulHeight ![mordellDupX (B : ℚ) q 1,mordellDupZ (B : ℚ) q 1] =
      mulHeight ![((mordellDupX B q.num (q.den : ℤ) : ℤ) : ℚ),
        ((mordellDupZ B q.num (q.den : ℤ) : ℤ) : ℚ)] := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hx : (q.num : ℚ) = q*(q.den : ℚ) := (div_eq_iff hd).mp q.num_div_den
  have ha : ((mordellDupX B q.num (q.den : ℤ) : ℤ) : ℚ) =
      (q.den : ℚ)^4*mordellDupX (B : ℚ) q 1 := by
    unfold mordellDupX
    push_cast
    rw [hx]
    ring
  have hc : ((mordellDupZ B q.num (q.den : ℤ) : ℤ) : ℚ) =
      (q.den : ℚ)^4*mordellDupZ (B : ℚ) q 1 := by
    unfold mordellDupZ
    push_cast
    rw [hx]
    ring
  have hv : ![((mordellDupX B q.num (q.den : ℤ) : ℤ) : ℚ),
        ((mordellDupZ B q.num (q.den : ℤ) : ℤ) : ℚ)] =
      (q.den : ℚ)^4 • ![mordellDupX (B : ℚ) q 1,mordellDupZ (B : ℚ) q 1] := by
    ext i
    fin_cases i
    · exact ha
    · exact hc
  rw [hv,mulHeight_smul_eq_mulHeight _ (pow_ne_zero _ hd)]

def rationalPointHeight (B : ℚ) : (cubeSquareCurve B).Point → ℕ
  | .zero => 1
  | .some x _ _ => max x.num.natAbs x.den

theorem rationalPointHeight_cast (B : ℚ) (P : (cubeSquareCurve B).Point) :
    (rationalPointHeight B P : ℝ) = mulHeight P.xRep := by
  cases P with
  | zero =>
    simp only [rationalPointHeight, Nat.cast_one]
    rw [← WeierstrassCurve.Affine.Point.zero_def, WeierstrassCurve.Affine.Point.xRep_zero]
    change (1 : ℝ)=mulHeight ![(1 : ℚ),0]
    rw [← mulHeight₁_div_eq_mulHeight]
    norm_num
  | some x y h =>
    change ((max x.num.natAbs x.den : ℕ) : ℝ) = mulHeight ![x,1]
    rw [← mulHeight₁_eq_mulHeight]
    exact (Rat.mulHeight₁_eq_max x).symm

theorem mordellHeightConstant_nonneg (B : ℤ) : 0 ≤ mordellHeightConstant B := by
  unfold mordellHeightConstant
  positivity

theorem mordellHeightConstant_one_le (B : ℤ) (hB : B ≠ 0) : 1 ≤ mordellHeightConstant B := by
  have hb : 1 ≤ B^2 := by have := sq_pos_of_ne_zero hB; omega
  unfold mordellHeightConstant
  nlinarith [abs_nonneg B]

theorem rationalMordell_point_height_double (B : ℤ) (hB : B ≠ 0)
    (P : (cubeSquareCurve (B : ℚ)).Point) :
    (mulHeight P.xRep)^4 ≤ (mordellHeightConstant B : ℝ)*mulHeight (P+P).xRep := by
  cases P with
  | zero =>
    change (mulHeight ![(1 : ℚ),0])^4 ≤ (mordellHeightConstant B : ℝ)*mulHeight ![(1 : ℚ),0]
    rw [← mulHeight₁_div_eq_mulHeight]
    norm_num
    exact_mod_cast mordellHeightConstant_one_le B hB
  | some x y h =>
    change (mulHeight ![x,1])^4 ≤ _
    rw [Rat.mulHeight_self_one_eq_mulHeight_num_den,
      rationalMordell_double_mulHeight,rationalMordell_dup_height_normalization]
    exact mordellDup_mulHeight_bound B x.num (x.den : ℤ) hB (Rat.isCoprime_num_den x)

def mordellTorsionHeightBound (B : ℤ) : ℕ := (mordellHeightConstant B).natAbs

theorem rationalMordell_natHeight_double (B : ℤ) (hB : B ≠ 0)
    (P : (cubeSquareCurve (B : ℚ)).Point) :
    (rationalPointHeight (B : ℚ) P)^4 ≤
      mordellTorsionHeightBound B * rationalPointHeight (B : ℚ) (P+P) := by
  have hc : (mordellTorsionHeightBound B : ℝ) = (mordellHeightConstant B : ℝ) := by
    have hi : (mordellTorsionHeightBound B : ℤ) = mordellHeightConstant B := by
      exact (Int.natCast_natAbs _).trans (abs_of_nonneg (mordellHeightConstant_nonneg B))
    exact_mod_cast hi
  have ht := rationalMordell_point_height_double B hB P
  rw [← rationalPointHeight_cast,← rationalPointHeight_cast,← hc] at ht
  exact_mod_cast ht

theorem rationalMordell_torsion_height_bound (B : ℤ) (hB : B ≠ 0)
    (P : (cubeSquareCurve (B : ℚ)).Point) (hP : IsOfFinAddOrder P) :
    rationalPointHeight (B : ℚ) P ≤ mordellTorsionHeightBound B :=
  torsion_height_bound_of_duplication (rationalPointHeight (B : ℚ))
    (mordellTorsionHeightBound B) (rationalMordell_natHeight_double B hB) P hP

theorem rationalMordell_torsion_x_bounds (B : ℤ) (hB : B ≠ 0) (x y : ℚ)
    (h : (cubeSquareCurve (B : ℚ)).Nonsingular x y)
    (hP : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y h)) :
    x.num.natAbs ≤ mordellTorsionHeightBound B ∧ x.den ≤ mordellTorsionHeightBound B := by
  have ht := rationalMordell_torsion_height_bound B hB _ hP
  exact ⟨(le_max_left _ _).trans ht,(le_max_right _ _).trans ht⟩

end OldestOpen.Khawwam
