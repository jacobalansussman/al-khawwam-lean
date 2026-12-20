import KhawwamCurve
import KhawwamFactors

/-!
Extension of the valuation argument in Dr. Hoot's ConcreteLocalFactors.
It works for a nonminimal input model too. This proves a sufficient test only.
In particular it cannot decide reduction when 12 divides v_p(Δ).
-/
namespace OldestOpen.Khawwam.Abel
open WeierstrassCurve

def signedDisc (B : ℤ) : ℤ := -432 * B^2

theorem mordell_disc (B : ℤ) (K : Type*) [Field K] :
    (mordell B K).Δ = (signedDisc B : K) := by
  simp [signedDisc, mordell, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  <;> ring

variable (B : ℤ) (p : ℕ) [Fact p.Prime]

theorem mordell_base :
    (mordell B ℚ).baseChange (Padic p) = mordell B (Padic p) := by
  ext <;> simp [mordell, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem mordell_no_mult :
    ¬ ((mordell B (Padic p)).minimal (PadicInt p)).HasMultiplicativeReduction
      (PadicInt p) := by
  have h4 : (mordell B (Padic p)).c₄ = 0 := by
    simp [mordell, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  intro h
  have h' := h.multiplicativeReduction
  simpa [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_c₄, h4] using h'

theorem mordell_good_requires (hn : B ≠ 0)
    (h : ((mordell B (Padic p)).minimal (PadicInt p)).HasGoodReduction (PadicInt p)) :
    (12:ℤ) ∣ (padicValInt p (signedDisc B) : ℤ) := by
  let C := ((mordell B (Padic p)).exists_isMinimal (PadicInt p)).choose
  have h0 : signedDisc B ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have h0' : (signedDisc B : Padic p) ≠ 0 := by exact_mod_cast h0
  have hv := KhawwamConcreteLocal.good_val_zero p _ h
  have hd : ((mordell B (Padic p)).minimal (PadicInt p)).Δ =
      ((C.u⁻¹ : (Padic p)ˣ) : Padic p)^12 * (signedDisc B : Padic p) := by
    simp only [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ, mordell_disc, C]
  rw [hd, Padic.valuation_mul (pow_ne_zero _ (Units.ne_zero _)) h0',
      Padic.valuation_pow, Padic.valuation_intCast] at hv
  norm_num at hv
  exact ⟨(C.u : Padic p).valuation, by linarith⟩

theorem mordell_local_bad (hn : B ≠ 0)
    (hv : ¬ (12:ℤ) ∣ (padicValInt p (signedDisc B) : ℤ)) :
    ((mordell B ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) = 1 := by
  rw [mordell_base]
  have hg : ¬ ((mordell B (Padic p)).minimal (PadicInt p)).HasGoodReduction
      (PadicInt p) := fun h => hv (mordell_good_requires B p hn h)
  have hs : ¬ ((mordell B (Padic p)).minimal (PadicInt p)).HasSplitMultiplicativeReduction
      (PadicInt p) := fun h => mordell_no_mult B p h.toHasMultiplicativeReduction
  simp [WeierstrassCurve.localPolynomial, hg, hs, mordell_no_mult]

/-- The other n=1 curve at 3 has v₃(Δ) = 9, hence additive reduction. -/
theorem match_at_three_neg432 :
    ((mordell (-432) ℚ).baseChange (Padic 3)).localPolynomial (PadicInt 3) =
      expectedPoly (-432) 3 := by
  rw [expected_three]
  apply mordell_local_bad _ _ (by norm_num)
  have hv : padicValInt 3 (signedDisc (-432)) = 9 := by
    change padicValNat 3 80621568 = 9
    have hl : 9 ≤ padicValNat 3 80621568 :=
      (padicValNat_dvd_iff_le (p:=3) (a:=80621568) (by decide)).mp (by decide)
    have hu : ¬ 10 ≤ padicValNat 3 80621568 := by
      intro h
      have hh := (padicValNat_dvd_iff_le (p:=3) (a:=80621568) (by decide)).mpr h
      exact (by decide : ¬ (3:ℕ)^10 ∣ 80621568) hh
    omega
  rw [hv]
  norm_num

#print axioms mordell_local_bad
#print axioms match_at_three_neg432
end OldestOpen.Khawwam.Abel
