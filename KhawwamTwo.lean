import KhawwamValuation

/-!
At 2, v₂(b)=4 is the exceptional case. The c₄ and c₆ equations reduce
to a finite obstruction modulo 64. A good model would force b/16 to be a
square modulo 4. This avoids appealing to a table of Kodaira symbols.
-/
namespace OldestOpen.Khawwam.Abel
open WeierstrassCurve

set_option maxHeartbeats 1600000 in
theorem mod64_cube : ∀ x : ZMod 64, 8*x^2 = 0 → x^3 = 0 := by decide

set_option maxHeartbeats 1600000 in
theorem mod64_square : ∀ x : ZMod 64, 432*x^2 ≠ 16 := by decide

theorem obstruction64 (M : WeierstrassCurve (PadicInt 2)) (x : PadicInt 2)
    (d : ℤ) (h4 : M.c₄ = 0) (h6 : M.c₆*x^6 = -216*(d : PadicInt 2)) :
    d % 4 ≠ 3 := by
  intro hd
  let φ : PadicInt 2 →+* ZMod 64 := PadicInt.toZModPow 6
  have h8 : 8*M.b₂^2 = 64*(3*M.b₄) := by
    unfold WeierstrassCurve.c₄ at h4
    linear_combination 8*h4
  have h8' := congrArg φ h8
  simp only [map_mul, map_pow, map_ofNat, show (64:ZMod 64)=0 by decide, zero_mul] at h8'
  have h3 := mod64_cube _ h8'
  have he : 432*((M.a₃*x^3)^2 - (d : PadicInt 2)) =
      M.b₂^3*x^6 - 64*(27*M.a₆*x^6) := by
    unfold WeierstrassCurve.c₄ at h4
    unfold WeierstrassCurve.c₆ WeierstrassCurve.b₆ at h6
    linear_combination -2*h6 - 3*M.b₂*x^6*h4
  have h := congrArg φ he
  simp only [map_mul, map_sub, map_pow, map_intCast, map_ofNat,
    show (64:ZMod 64)=0 by decide, h3, zero_mul, sub_zero] at h
  have hd' : (432 : ZMod 64) * (d : ZMod 64) = 16 := by
    have hd'' : d = 4 * (d/4) + 3 := by omega
    have hh : (d : ZMod 64) = 4 * ((d/4 : ℤ) : ZMod 64) + 3 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using congrArg (fun y : ℤ => (y : ZMod 64)) hd''
    rw [hh, mul_add, ← mul_assoc, show (432:ZMod 64)*4=0 by decide, zero_mul, zero_add]
    decide
  rw [mul_sub, sub_eq_zero, hd'] at h
  exact mod64_square _ h

theorem good_two_residue (b : ℤ) (hb : b ≠ 0)
    (hf : ¬ (2:ℤ)^6 ∣ b)
    (hg : ((mordell b (Padic 2)).minimal (PadicInt 2)).HasGoodReduction (PadicInt 2)) :
    b % 64 = 16 := by
  have he := two_exponent b hb hg hf
  have hd : (16:ℤ) ∣ b := (padicValInt_dvd_iff (p:=2) 4 b).mpr (Or.inr he.ge)
  have hh : ¬ (32:ℤ) ∣ b := by
    intro h
    have hu := (padicValInt_dvd_iff (p:=2) 5 b).mp h
    omega
  let d := b / 16
  have bd : b = 16*d := by dsimp [d]; omega
  let W := mordell b (Padic 2)
  let C := (W.exists_isMinimal (PadicInt 2)).choose
  let V := W.minimal (PadicInt 2)
  let M := V.integralModel (PadicInt 2)
  have hval : (C.u : Padic 2).valuation = 1 := by
    have hv : V.Δ.valuation = 0 := KhawwamConcreteLocal.good_val_zero 2 _ hg
    have hd' : V.Δ = ((C.u⁻¹ : (Padic 2)ˣ) : Padic 2)^12 * (signedDisc b : Padic 2) := by
      simp only [V, W, C, WeierstrassCurve.minimal, variableChange_Δ, mordell_disc]
    have hz : signedDisc b ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
    have hz' : (signedDisc b : Padic 2) ≠ 0 := by exact_mod_cast hz
    have h432 : padicValInt 2 (-432) = 4 := by
      have h1 := (padicValInt_dvd_iff (p:=2) 4 (-432)).mp (by decide)
      have h2 := mt (padicValInt_dvd_iff (p:=2) 5 (-432)).mpr
        (by decide : ¬ (2:ℤ)^5 ∣ -432)
      omega
    rw [hd',Padic.valuation_mul (pow_ne_zero _ (Units.ne_zero _)) hz',
      Padic.valuation_pow, Padic.valuation_intCast, disc_exponent b 2 hb, h432, he] at hv
    norm_num at hv
    linarith
  have hn : ‖(C.u : Padic 2)/2‖ ≤ 1 := by
    have ht : ‖(2 : Padic 2)‖ = (2 : ℝ)⁻¹ := by
      simpa using (Padic.norm_p (p:=2))
    rw [norm_div, Padic.norm_eq_zpow_neg_valuation (Units.ne_zero _), hval, ht]
    norm_num
  let x : PadicInt 2 := ⟨(C.u : Padic 2)/2, hn⟩
  have h4 : M.c₄ = 0 := by
    apply PadicInt.ext
    change algebraMap (PadicInt 2) (Padic 2) (V.integralModel (PadicInt 2)).c₄ = 0
    rw [integralModel_c₄_eq]
    have hw : W.c₄ = 0 := by
      simp [W, mordell, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    simp [V, WeierstrassCurve.minimal, variableChange_c₄, hw]
  have h6 : M.c₆*x^6 = -216*(d : PadicInt 2) := by
    apply PadicInt.ext
    push_cast
    have hw : W.c₆ = -864*(b:Padic 2) := by
      simp [W, mordell, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring
    have hv : (M.c₆ : Padic 2) = ((C.u : Padic 2)⁻¹)^6 * (-864*(b:Padic 2)) := by
      change algebraMap (PadicInt 2) (Padic 2) (V.integralModel (PadicInt 2)).c₆ = _
      rw [integralModel_c₆_eq]
      simp only [V,WeierstrassCurve.minimal,variableChange_c₆,hw,C,Units.val_inv_eq_inv_val]
    rw [hv, show (x:Padic 2) = (C.u:Padic 2)/2 from rfl]
    have hb' : (b:Padic 2) = 16*(d:Padic 2) := by exact_mod_cast bd
    rw [hb',show ((216 : PadicInt 2) : Padic 2) = 216 by rfl]
    field_simp <;> ring
  have hobs := obstruction64 M x d h4 h6
  omega

theorem count_two (z : ZMod 2) : finiteCount 2 1 z = 2 := by
  fin_cases z <;> decide

theorem good_two_model (b : ℤ) (hb : b ≠ 0) (h : b % 64 = 16) :
    ((mordell b ℚ).baseChange (Padic 2)).localPolynomial (PadicInt 2) =
      1 + Polynomial.C (2:ℤ) * Polynomial.X ^ 2 := by
  let d := b / 64
  have he : b = 16 + 64*d := by dsimp [d]; omega
  have hu : ¬ ((2:ℕ):ℤ) ∣ -27 * ((1:ℤ)^2 + 4*d)^2 := by
    have h1 : ¬ (2:ℤ) ∣ (1:ℤ)^2 + 4*d := by norm_num <;> omega
    have hp : Prime (2:ℤ) := by norm_num
    intro hd
    rcases hp.dvd_or_dvd hd with e|e
    · exact (by decide : ¬ (2:ℤ) ∣ -27) e
    exact h1 (hp.dvd_of_dvd_pow e)
  have iso : ∃ v : VariableChange (Padic 2),
      v • mordell b (Padic 2) = shape (Padic 2) 1 d := by
    refine ⟨⟨Units.mk0 2 (by norm_num),0,0,4⟩, ?_⟩
    have h' : (b:Padic 2) = 16+64*(d:Padic 2) := by exact_mod_cast he
    ext <;> simp [mordell,shape,variableChange_def,Units.val_inv_eq_inv_val,h']
      <;> field_simp <;> ring
  rw [good_poly b 1 d 2 hb hu iso]
  norm_num [count_two]

theorem two_any (B : ℤ) (hn : B ≠ 0) :
    ((mordell B ℚ).baseChange (Padic 2)).localPolynomial (PadicInt 2) =
      expectedPoly B 2 := by
  rw [core_transport B 2 hn]
  by_cases h : core B % 64 = 16
  · rw [good_two_model _ (core_ne hn) h]
    simp [expectedPoly, traceAt, detAt, goodAt, h]
  rw [expected_two_bad B h, mordell_base]
  have hg : ¬ ((mordell (core B) (Padic 2)).minimal (PadicInt 2)).HasGoodReduction
      (PadicInt 2) := fun hg => h (good_two_residue _ (core_ne hn)
        (core_free hn (by decide : Nat.Prime 2)) hg)
  have hs : ¬ ((mordell (core B) (Padic 2)).minimal (PadicInt 2)).HasSplitMultiplicativeReduction
      (PadicInt 2) := fun hs => mordell_no_mult _ _ hs.toHasMultiplicativeReduction
  simp [WeierstrassCurve.localPolynomial,hg,hs,mordell_no_mult]

/-- The uniform local target. No assumptions about level or BSD occur here. -/
theorem all_local (B : ℤ) (hn : B ≠ 0) : LocalMatch B (mordell B ℚ) := by
  rintro ⟨p,hp⟩
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : p = 2
  · subst p
    exact two_any B hn
  exact odd_any B p hn h

#print axioms obstruction64
#print axioms good_two_residue
#print axioms all_local
end OldestOpen.Khawwam.Abel
