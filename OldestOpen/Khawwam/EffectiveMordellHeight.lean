import OldestOpen.Khawwam.ArithmeticDrivers

namespace OldestOpen.Khawwam

def mordellDupX {R : Type*} [CommRing R] (B x z : R) : R := x^4-8*B*x*z^3

def mordellDupZ {R : Type*} [CommRing R] (B x z : R) : R := 4*z*(x^3+B*z^3)

theorem mordellDup_bezout_x {R : Type*} [CommRing R] (B x z : R) :
    (9*x^3+8*B*z^3)*mordellDupX B x z +
      (16*B*x*z^2)*mordellDupZ B x z = 9*x^7 := by
  unfold mordellDupX mordellDupZ
  ring

theorem mordellDup_bezout_z {R : Type*} [CommRing R] (B x z : R) :
    (4*z*x^2)*mordellDupX B x z -
      (x^3-9*B*z^3)*mordellDupZ B x z = 36*B^2*z^7 := by
  unfold mordellDupX mordellDupZ
  ring

theorem mordellDup_common_divisor (B x z d : ℤ) (hcop : IsCoprime x z)
    (hx : d ∣ mordellDupX B x z) (hz : d ∣ mordellDupZ B x z) : d ∣ 36*B^2 := by
  have hdx : d ∣ 9*x^7 := by
    rw [← mordellDup_bezout_x B x z]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hz _)
  have hdz : d ∣ 36*B^2*z^7 := by
    rw [← mordellDup_bezout_z B x z]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hz _)
  have hdx' : d ∣ 36*B^2*x^7 := by
    convert dvd_mul_of_dvd_right hdx (4*B^2) using 1 <;> ring
  have hpow : IsCoprime (x^7) (z^7) := hcop.pow
  obtain ⟨u,v,huv⟩ := hpow
  have ht := dvd_add (dvd_mul_of_dvd_right hdx' u) (dvd_mul_of_dvd_right hdz v)
  convert ht using 1
  linear_combination -(36*B^2)*huv

theorem mordellDup_gcd_dvd (B x z : ℤ) (hcop : IsCoprime x z) :
    (Int.gcd (mordellDupX B x z) (mordellDupZ B x z) : ℤ) ∣ 36*B^2 :=
  mordellDup_common_divisor B x z _ hcop (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)

theorem mordellDup_arch_bound (B x z : ℤ) (hB : B ≠ 0) :
    (max |x| |z|)^4 ≤ (9+24* |B|) * max |mordellDupX B x z| |mordellDupZ B x z| := by
  let H := max |x| |z|
  let M := max |mordellDupX B x z| |mordellDupZ B x z|
  have hx : |x| ≤ H := le_max_left _ _
  have hz : |z| ≤ H := le_max_right _ _
  have ha : |mordellDupX B x z| ≤ M := le_max_left _ _
  have hc : |mordellDupZ B x z| ≤ M := le_max_right _ _
  have hH : 0 ≤ H := (abs_nonneg x).trans hx
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  have hb : 1 ≤ |B| := by have := abs_pos.mpr hB; omega
  have hb2 : 1 ≤ B^2 := by nlinarith [sq_abs B]
  have hp : |9*x^3+8*B*z^3| ≤ (9+8* |B|)*H^3 := by
    calc
      _ ≤ |9*x^3|+|8*B*z^3| := abs_add_le _ _
      _ = 9* |x| ^3+8* |B| * |z| ^3 := by simp [abs_mul,abs_pow]
      _ ≤ 9*H^3+8* |B| *H^3 := by gcongr
      _ = _ := by ring
  have hq : |16*B*x*z^2| ≤ 16* |B| *H^3 := by
    calc
      _ = 16* |B| * |x| * |z| ^2 := by simp [abs_mul,abs_pow]
      _ ≤ 16* |B| *H*H^2 := by gcongr
      _ = _ := by ring
  have hr : |4*z*x^2| ≤ 4*H^3 := by
    calc
      _ = 4* |z| * |x| ^2 := by simp [abs_mul,abs_pow]
      _ ≤ 4*H*H^2 := by gcongr
      _ = _ := by ring
  have hs : |x^3-9*B*z^3| ≤ (1+9* |B|)*H^3 := by
    calc
      _ ≤ |x^3|+|9*B*z^3| := abs_sub _ _
      _ = |x| ^3+9* |B| * |z| ^3 := by simp [abs_mul,abs_pow]
      _ ≤ H^3+9* |B| *H^3 := by gcongr
      _ = _ := by ring
  have hxx : 9* |x| ^7 ≤ (9+24* |B|)*H^3*M := by
    calc
      _ = |9*x^7| := by simp [abs_mul,abs_pow]
      _ = |(9*x^3+8*B*z^3)*mordellDupX B x z +
          (16*B*x*z^2)*mordellDupZ B x z| := congrArg abs (mordellDup_bezout_x B x z).symm
      _ ≤ |9*x^3+8*B*z^3| * |mordellDupX B x z| +
          |16*B*x*z^2| * |mordellDupZ B x z| := by
        rw [← abs_mul (9*x^3+8*B*z^3) (mordellDupX B x z),
          ← abs_mul (16*B*x*z^2) (mordellDupZ B x z)]
        exact abs_add_le _ _
      _ ≤ ((9+8* |B|)*H^3)*M + (16* |B| *H^3)*M := by gcongr
      _ = _ := by ring
  have hzz : 36*B^2* |z| ^7 ≤ (5+9* |B|)*H^3*M := by
    calc
      _ = |36*B^2*z^7| := by simp [abs_mul,abs_pow,sq_abs]
      _ = |(4*z*x^2)*mordellDupX B x z -
          (x^3-9*B*z^3)*mordellDupZ B x z| := congrArg abs (mordellDup_bezout_z B x z).symm
      _ ≤ |4*z*x^2| * |mordellDupX B x z| +
          |x^3-9*B*z^3| * |mordellDupZ B x z| := by
        rw [← abs_mul (4*z*x^2) (mordellDupX B x z),
          ← abs_mul (x^3-9*B*z^3) (mordellDupZ B x z)]
        exact abs_sub _ _
      _ ≤ (4*H^3)*M + ((1+9* |B|)*H^3)*M := by gcongr
      _ = _ := by ring
  have hx7 : |x| ^7 ≤ (9+24* |B|)*H^3*M := by nlinarith [pow_nonneg (abs_nonneg x) 7]
  have hz7 : |z| ^7 ≤ (9+24* |B|)*H^3*M := by
    calc
      _ ≤ 36*B^2* |z| ^7 := by nlinarith [pow_nonneg (abs_nonneg z) 7]
      _ ≤ (5+9* |B|)*H^3*M := hzz
      _ ≤ (9+24* |B|)*H^3*M := by gcongr <;> omega
  have h7 : H^7 ≤ (9+24* |B|)*H^3*M := by
    rcases le_total |x| |z| with h | h
    · have he : H=|z| := max_eq_right h
      simpa only [he] using hz7
    · have he : H=|x| := max_eq_left h
      simpa only [he] using hx7
  change H^4 ≤ (9+24* |B|)*M
  by_cases hh : H=0
  · rw [hh]; norm_num; positivity
  · have hpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hh)
    apply (mul_le_mul_iff_of_pos_left (pow_pos hpos 3)).mp
    calc
      H^3*H^4 = H^7 := by ring
      _ ≤ (9+24* |B|)*H^3*M := h7
      _ = H^3*((9+24* |B|)*M) := by ring

def mordellHeightConstant (B : ℤ) : ℤ := (9+24* |B|)*(36*B^2)

theorem mordellDup_gcd_pos (B x z : ℤ) (hB : B ≠ 0) (hcop : IsCoprime x z) :
    0 < (Int.gcd (mordellDupX B x z) (mordellDupZ B x z) : ℤ) := by
  have hd := mordellDup_gcd_dvd B x z hcop
  have hR : (36*B^2 : ℤ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hB)
  have hg : (Int.gcd (mordellDupX B x z) (mordellDupZ B x z) : ℤ) ≠ 0 := by
    intro h
    rw [h] at hd
    exact hR (zero_dvd_iff.mp hd)
  exact lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hg)

theorem mordellDup_normalized_height_bound (B x z : ℤ)
    (hB : B ≠ 0) (hcop : IsCoprime x z) :
    let g : ℤ := Int.gcd (mordellDupX B x z) (mordellDupZ B x z)
    (max |x| |z|)^4 ≤ mordellHeightConstant B *
      max |mordellDupX B x z / g| |mordellDupZ B x z / g| := by
  let A := mordellDupX B x z
  let C := mordellDupZ B x z
  let g : ℤ := Int.gcd A C
  let N := max |A/g| |C/g|
  have hg : 0 < g := mordellDup_gcd_pos B x z hB hcop
  have hgd : g ∣ 36*B^2 := mordellDup_gcd_dvd B x z hcop
  have hgR : g ≤ 36*B^2 := Int.le_of_dvd (by positivity) hgd
  have hA : |A| = g* |A/g| := by
    calc
      _ = |(A/g)*g| := congrArg abs (Int.ediv_mul_cancel (Int.gcd_dvd_left A C)).symm
      _ = g* |A/g| := by rw [abs_mul,abs_of_pos hg,mul_comm]
  have hC : |C| = g* |C/g| := by
    calc
      _ = |(C/g)*g| := congrArg abs (Int.ediv_mul_cancel (Int.gcd_dvd_right A C)).symm
      _ = g* |C/g| := by rw [abs_mul,abs_of_pos hg,mul_comm]
  have hM : max |A| |C| ≤ (36*B^2)*N := by
    apply max_le
    · rw [hA]
      exact mul_le_mul hgR (le_max_left _ _) (abs_nonneg _) (by positivity)
    · rw [hC]
      exact mul_le_mul hgR (le_max_right _ _) (abs_nonneg _) (by positivity)
  change (max |x| |z|)^4 ≤ mordellHeightConstant B * N
  calc
    _ ≤ (9+24* |B|)*max |A| |C| := mordellDup_arch_bound B x z hB
    _ ≤ (9+24* |B|)*((36*B^2)*N) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by unfold mordellHeightConstant; ring

theorem mordellDup_infinity (B x : ℤ) :
    mordellDupX B x 0 = x^4 ∧ mordellDupZ B x 0 = 0 := by
  simp [mordellDupX,mordellDupZ]

theorem mordellDup_orderTwo {R : Type*} [CommRing R] (B x z : R)
    (he : x^3+B*z^3=0) :
    mordellDupX B x z = 9*x^4 ∧ mordellDupZ B x z = 0 := by
  constructor
  · unfold mordellDupX
    linear_combination -8*x*he
  · simp [mordellDupZ,he]

/-- A quartic duplication inequality gives a uniform bound on every torsion orbit. -/
theorem torsion_height_bound_of_duplication {G : Type*} [AddCommGroup G]
    (H : G → ℕ) (C : ℕ) (hdup : ∀ P, (H P)^4 ≤ C*H (P+P))
    (P : G) (hP : IsOfFinAddOrder P) : H P ≤ C := by
  classical
  letI : Finite (AddSubgroup.zmultiples P) := hP.finite_zmultiples
  obtain ⟨Q,hQ⟩ := Finite.exists_max (fun Q : AddSubgroup.zmultiples P => H (Q : G))
  have hqq : H ((Q : G)+(Q : G)) ≤ H (Q : G) := hQ (Q+Q)
  have h4 : (H (Q : G))^4 ≤ C*H (Q : G) :=
    (hdup Q).trans (Nat.mul_le_mul_left C hqq)
  have hb : H (Q : G) ≤ C := by
    by_cases hz : H (Q : G)=0
    · omega
    · have hp : 0 < H (Q : G) := Nat.pos_of_ne_zero hz
      have hs : 1 ≤ (H (Q : G))^2 := by nlinarith
      have h24 : (H (Q : G))^2 ≤ (H (Q : G))^4 := by
        nlinarith [Nat.mul_le_mul_left ((H (Q : G))^2) hs]
      apply (mul_le_mul_iff_of_pos_right hp).mp
      simpa only [pow_two] using h24.trans h4
  exact (hQ ⟨P,AddSubgroup.mem_zmultiples P⟩).trans hb

theorem rationalMordell_xRep_double_yne (B x y : ℚ)
    (h : (cubeSquareCurve B).Nonsingular x y) (hy : y ≠ 0) :
    (WeierstrassCurve.Affine.Point.some x y h +
      WeierstrassCurve.Affine.Point.some x y h).xRep =
      ![mordellDupX B x 1 / mordellDupZ B x 1,1] := by
  have hn : y ≠ (cubeSquareCurve B).negY x y := by
    intro hh
    have hh' : y = -y := by simpa [cubeSquareCurve,WeierstrassCurve.Affine.negY] using hh
    exact hy (by linarith)
  rw [WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_ne h hn]
  simp only [cubeSquareCurve,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,mordellDupX,mordellDupZ]
  congr 2 <;> ring

theorem rationalMordell_xRep_double_yzero (B x y : ℚ)
    (h : (cubeSquareCurve B).Nonsingular x y) (hy : y=0) :
    (WeierstrassCurve.Affine.Point.some x y h +
      WeierstrassCurve.Affine.Point.some x y h).xRep = ![1,0] := by
  apply WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_eq h
  simp [hy,cubeSquareCurve,WeierstrassCurve.Affine.negY]

end OldestOpen.Khawwam
