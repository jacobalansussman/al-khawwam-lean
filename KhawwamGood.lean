import KhawwamBadPrimes
import KhawwamSixth
import KhawwamLiteModel
import Mathlib.NumberTheory.Padics.RingHoms

namespace OldestOpen.Khawwam.Abel
open WeierstrassCurve Polynomial
noncomputable section

/-- Both integral models are covered. A=0 for p>3 and A=1 in characteristic 2. -/
def shape (R : Type) [CommRing R] (a b : ℤ) : WeierstrassCurve R :=
  ⟨0,0,a,0,b⟩

theorem shape_disc (R : Type) [CommRing R] (a b : ℤ) :
    (shape R a b).Δ = ((-27 * (a^2 + 4*b)^2 : ℤ) : R) := by
  simp [shape, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem mordell_elliptic (B : ℤ) (p : ℕ) [Fact p.Prime] (hn : B ≠ 0) :
    (mordell B (Padic p)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [mordell_disc]
  have h : signedDisc B ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  exact_mod_cast h

theorem integral_unit (p : ℕ) [Fact p.Prime] (z : ℤ) (h : ¬ (p:ℤ) ∣ z) :
    IsUnit (z : PadicInt p) := by
  by_contra hu
  exact h ((PadicInt.norm_int_lt_one_iff_dvd z).mp (PadicInt.not_isUnit_iff.mp hu))

theorem count_card (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (hd : (shape (ZMod p) a b).Δ ≠ 0) :
    Nat.card (shape (ZMod p) a b).toAffine.Point =
      finiteCount p (a : ZMod p) (b : ZMod p) + 1 := by
  classical
  letI : (shape (ZMod p) a b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  rw [Nat.card_congr (shape (ZMod p) a b).toAffine.pointEquiv]
  change Nat.card (Option {xy : ZMod p × ZMod p //
    (shape (ZMod p) a b).toAffine.Equation xy.1 xy.2}) = _
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype,finiteCount,Affine.equation_iff,shape]

theorem good_poly (B a b : ℤ) (p : ℕ) [Fact p.Prime] (hB : B ≠ 0)
    (hd : ¬ (p:ℤ) ∣ (-27 * (a^2 + 4*b)^2))
    (iso : ∃ v : VariableChange (Padic p),
      v • mordell B (Padic p) = shape (Padic p) a b) :
    ((mordell B ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) =
      1 - C ((p:ℤ) - finiteCount p (a : ZMod p) (b : ZMod p)) * X +
        C (p:ℤ) * X ^ 2 := by
  let M := shape (PadicInt p) a b
  letI := mordell_elliptic B p hB
  have hu : IsUnit M.Δ := by
    unfold M
    rw [shape_disc]
    exact integral_unit p _ hd
  have hm : LiteEC.IsModel (mordell B (Padic p)) M := by
    refine ⟨?_, LiteEC.economical_of_semistable _ (Or.inl hu)⟩
    obtain ⟨v,hv⟩ := iso
    refine ⟨v,hv.trans ?_⟩
    ext <;> simp [M,shape,WeierstrassCurve.map]
  have hΔ : (shape (ZMod p) a b).Δ ≠ 0 := by
    rw [shape_disc, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have hmap : (M.map (IsLocalRing.residue (PadicInt p))).map
      (PadicInt.residueField (p:=p)).toRingHom = shape (ZMod p) a b := by
    ext <;> simp [M,shape,WeierstrassCurve.map]
  rw [mordell_base, LiteEC.localPolynomial_eq, hm.localPair_eq,
    ← LiteEC.redPair_equiv _ (PadicInt.residueField (p:=p)), hmap, LiteEC.redPair, if_pos hΔ,
    count_card p a b hΔ, Nat.card_eq_fintype_card, ZMod.card]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]

theorem change_short (B : ℤ) (hn : B ≠ 0) (K : Type) [Field K] [CharZero K] :
    ∃ v : VariableChange K, v • mordell B K = mordell (core B) K := by
  have h : (divisor6 B.natAbs : K) ≠ 0 := by exact_mod_cast divisor_ne hn
  have he : (core B : K) * (divisor6 B.natAbs : K)^6 = (B:K) := by
    exact_mod_cast sixth_decomp_int hn
  refine ⟨⟨Units.mk0 _ h,0,0,0⟩, ?_⟩
  ext <;> simp [variableChange_def, mordell, Units.val_inv_eq_inv_val]
  <;> rw [← he] <;> field_simp

theorem core_transport (B : ℤ) (p : ℕ) [Fact p.Prime] (hn : B ≠ 0) :
    ((mordell B ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) =
    ((mordell (core B) ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) := by
  letI := mordell_elliptic B p hn
  letI := mordell_elliptic (core B) p (core_ne hn)
  have hm := LiteEC.isModel (PadicInt p) (mordell (core B) (Padic p))
  have hm' : LiteEC.IsModel (mordell B (Padic p)) (LiteEC.model (PadicInt p)
      (mordell (core B) (Padic p))) := by
    obtain ⟨v,hv⟩ := change_short B hn (Padic p)
    obtain ⟨w,hw⟩ := hm.iso
    exact ⟨⟨w*v,by rw [mul_smul, hv, hw]⟩,hm.eco⟩
  rw [mordell_base, mordell_base, LiteEC.localPolynomial_eq, LiteEC.localPolynomial_eq,
    hm'.localPair_eq, hm.localPair_eq]

theorem odd_good (B : ℤ) (p : ℕ) [Fact p.Prime] (hn : B ≠ 0)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (hb : ¬ (p:ℤ) ∣ core B) :
    ((mordell B ℚ).baseChange (Padic p)).localPolynomial (PadicInt p) =
      expectedPoly B p := by
  have hp := (Fact.out : p.Prime)
  have h : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2' : ¬ (p:ℤ) ∣ 2 := by
    exact_mod_cast (show ¬ p ∣ 2 from fun d => h2 ((Nat.prime_dvd_prime_iff_eq hp
      (by decide : Nat.Prime 2)).mp d))
  have h3' : ¬ (p:ℤ) ∣ 3 := by
    exact_mod_cast (show ¬ p ∣ 3 from fun d => h3 ((Nat.prime_dvd_prime_iff_eq hp
      (by decide : Nat.Prime 3)).mp d))
  have hd : ¬ (p:ℤ) ∣ (-27 * ((0:ℤ)^2 + 4 * core B)^2) := by
    rw [show (-27 * ((0:ℤ)^2 + 4 * core B)^2) = -(3^3 * (2^2 * core B)^2) by ring]
    rw [dvd_neg]
    intro e
    rcases h.dvd_or_dvd e with e|e
    · exact h3' (h.dvd_of_dvd_pow e)
    rcases h.dvd_or_dvd (h.dvd_of_dvd_pow e) with e|e
    · exact h2' (h.dvd_of_dvd_pow e)
    exact hb e
  have iso : ∃ v : VariableChange (Padic p),
      v • mordell B (Padic p) = shape (Padic p) 0 (core B) := by
    obtain ⟨v,hv⟩ := change_short B hn (Padic p)
    exact ⟨v, by rw [hv]; simp [mordell,shape]⟩
  have he := trace_good_odd (core B) p h2 h3 (mt Int.dvd_of_emod_eq_zero hb)
  rw [good_poly B 0 (core B) p hn hd iso, expectedPoly, he.1, he.2]
  simp [affineCount, hp.ne_zero]

end
end OldestOpen.Khawwam.Abel
