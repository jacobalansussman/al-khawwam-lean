import OAI.NumberTheory.Transcendence.MixedTate.Modular.Galois
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.Transcendence
open MixedTate MixedTate.Elliptic MixedTate.Modular
open Weight Weight.Descent
open Matrix IntermediateField UpperHalfPlane
open ModularForm
open scoped MatrixGroups
variable {N d : ℕ} [NeZero N]

def shear (t : ℤ) : SL(2,ℤ) := ⟨!![1,0;t,1], by simp [Matrix.det_fin_two]⟩

theorem power_slash {g : ℍ → ℂ} {t : ℤ} {z : ℂ}
    (he : g ∣[wt 0] (shear t) = z • g) (k : ℕ) :
    g ∣[wt 0] (shear (t*k)) = z^k • g := by
  induction k with
  | zero =>
    have ho : shear 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp [ho, SlashAction.slash_one]
  | succ k ih =>
    have h : shear (t*(↑(k+1 : ℕ))) = shear (t*k) * shear t := by
      apply Subtype.ext
      change !![(1:ℤ),0;t*↑(k+1 : ℕ),1] = !![1,0;t*↑k,1] * !![1,0;t,1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [h, SlashAction.slash_mul, ih, SL_smul_slash, he, smul_smul, pow_succ]

theorem send_power {z : ℂ} (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (r : ℕ) (hr : r.Coprime d) : ∃ σ : Gal(ℂ/ℚ), σ z = z^r := by
  have hc : IsConjRoot ℚ z (z^r) := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hz hd,
      ← Polynomial.cyclotomic_eq_minpoly_rat (hz.pow_of_coprime r hr) hd]
  have hi : IsIntegral ℚ z := (hz.isIntegral hd).tower_top
  obtain ⟨σ,hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton z)
    ((algHomAdjoinIntegralEquiv ℚ hi).symm
      ⟨z^r, (isConjRoot_iff_mem_minpoly_aroots hi).mp hc⟩)
  exact ⟨σ,(hσ (AdjoinSimple.gen ℚ z)).trans (algHomAdjoinIntegralEquiv_symm_apply_gen ..)⟩

/-- Rational Fourier coefficients force every unit to square to 1 modulo
the exact order of a lower-shear eigenvalue. -/
theorem square_units [QGalois] {g : Weight.Forms 0 N} {t : ℤ} {z : ℂ}
    (hg : (g : ℍ → ℂ) ≠ 0) (hrat : ∀ n, ∃ r : ℚ, coeff g n = (r : ℂ))
    (he : (g : ℍ → ℂ) ∣[wt 0] (shear t) = z • (g : ℍ → ℂ))
    (hd : 0 < d) (hdN : d ∣ N) (hz : IsPrimitiveRoot z d)
    (r : ℕ) (hr : r.Coprime d) : r*r ≡ 1 [MOD d] := by
  obtain ⟨σ,ha⟩ := send_power hd hz r hr
  obtain ⟨u,hu⟩ := exists_cyclo σ N
  have ht : Twinned σ g g := by
    apply twinned_iff.mpr
    intro n
    obtain ⟨q,hq⟩ := hrat n
    rw [hq, map_ratCast]
  let k := (↑u⁻¹ : ZMod N).val
  let j := (↑u : ZMod N).val
  have heq : Twists u (shear t) (shear (t*k)) := by
    constructor <;> simp [shear,k]
  have hzN := (hz.pow_eq_one_iff_dvd N).mpr hdN
  have hzj : z^j = z^r := (hu z hzN).symm.trans ha
  have hzk : z^k = z^r := by
    have e := ht.eigen hu heq he
    rw [power_slash he,ha] at e
    exact smul_left_injective ℂ hg e
  have hjk : j*k ≡ 1 [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [j,k]
  have he1 : z^(r*r) = z^1 := by
    calc
      _ = (z^r)^r := pow_mul .. 
      _ = (z^j)^r := by rw [hzj]
      _ = (z^r)^j := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (z^k)^j := by rw [hzk]
      _ = z^1 := by
        rw [← pow_mul,mul_comm]
        exact pow_eq_pow_of_modEq hjk hzN
  exact hz.pow_inj (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) (by
    rw [← pow_eq_pow_mod _ hz.pow_eq_one, ← pow_eq_pow_mod 1 hz.pow_eq_one, he1])

#print axioms square_units
end OldestOpen.Khawwam.Orbit
