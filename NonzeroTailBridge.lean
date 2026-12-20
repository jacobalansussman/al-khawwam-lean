import NonzeroEnclosures
import CentralTail
namespace OldestOpen.Khawwam

def geometricEps (k : ℕ) : ℚ := (1/2)^k
theorem geometricEps_pos (k : ℕ) : 0 < geometricEps k := by
  unfold geometricEps
  positivity

def geometricCutoff (C q : ℚ) (hC : 0<C) (hq : q<1) (k : ℕ) : ℕ :=
  CentralTail.cutoff C q (geometricEps k) hC hq (geometricEps_pos k)

/-- This connects the existing tail theorem to a nonzero probe. The rational
prefixError enclosures are still supplied executable data with a proved error bound. -/
def enclosuresOfGeometricSeries (E : WeierstrassCurve ℚ)
    (u : ℕ → ℂ) (C q : ℚ) (hC : 0<C) (hq0 : 0≤q) (hq1 : q<1)
    (majorant : ∀ n, ‖u n‖ ≤ (C:ℝ)*(q:ℝ)^n)
    (center : ℕ → ℚ × ℚ)
    (prefixError : ∀ k,
      ‖(∑ n ∈ Finset.range (geometricCutoff C q hC hq1 k),u n) -
        (⟨(center k).1,(center k).2⟩:ℂ)‖ ≤ (geometricEps k:ℝ))
    (identify : ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L →
      L 1 = ∑' n,u n) : OfficialCentralEnclosures E where
  realCenter k := (center k).1
  imagCenter k := (center k).2
  radius k := 2*geometricEps k
  radius_nonneg k := le_of_lt (mul_pos (by norm_num) (geometricEps_pos k))
  encloses L hL k := by
    have ht : ‖L 1 - ∑ n ∈ Finset.range (geometricCutoff C q hC hq1 k),u n‖ ≤
        (geometricEps k:ℝ) := by
      rw [identify L hL]
      exact le_of_lt (CentralTail.cutoff_error u C q (geometricEps k)
        hC hq0 hq1 (geometricEps_pos k) majorant)
    have hb : ‖L 1 - (⟨(center k).1,(center k).2⟩:ℂ)‖ ≤
        ((2*geometricEps k:ℚ):ℝ) := by
      have h := (norm_add_le
        (L 1 - ∑ n ∈ Finset.range (geometricCutoff C q hC hq1 k),u n)
        ((∑ n ∈ Finset.range (geometricCutoff C q hC hq1 k),u n) -
          (⟨(center k).1,(center k).2⟩:ℂ))).trans (add_le_add ht (prefixError k))
      rw [sub_add_sub_cancel] at h
      simpa only [Rat.cast_mul,Rat.cast_ofNat,two_mul,Rat.cast_add] using h
    exact ⟨(Complex.abs_re_le_norm _).trans hb,(Complex.abs_im_le_norm _).trans hb⟩
  shrinks e he := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos he) (by norm_num : (1/2:ℝ)<1)
    refine ⟨k,?_⟩
    have h : ((geometricEps k:ℚ):ℝ)<e/2 := by
      simpa [geometricEps] using hk
    push_cast
    linarith

def probeOfGeometricSeries (E : WeierstrassCurve ℚ)
    (u : ℕ → ℂ) (C q : ℚ) (hC : 0<C) (hq0 : 0≤q) (hq1 : q<1)
    (majorant : ∀ n, ‖u n‖ ≤ (C:ℝ)*(q:ℝ)^n)
    (center : ℕ → ℚ × ℚ)
    (prefixError : ∀ k,
      ‖(∑ n ∈ Finset.range (geometricCutoff C q hC hq1 k),u n) -
        (⟨(center k).1,(center k).2⟩:ℂ)‖ ≤ (geometricEps k:ℝ))
    (identify : ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L →
      L 1 = ∑' n,u n) : OfficialCentralNonzeroProbe E :=
  (enclosuresOfGeometricSeries E u C q hC hq0 hq1 majorant center prefixError identify).toProbe

theorem geometricProbe_hit (E : WeierstrassCurve ℚ)
    (u : ℕ → ℂ) (C q : ℚ) (hC : 0<C) (hq0 : 0≤q) (hq1 : q<1)
    (majorant : ∀ n, ‖u n‖ ≤ (C:ℝ)*(q:ℝ)^n) (center : ℕ → ℚ × ℚ)
    (prefixError : ∀ k,
      ‖(∑ n ∈ Finset.range (geometricCutoff C q hC hq1 k),u n) -
        (⟨(center k).1,(center k).2⟩:ℂ)‖ ≤ (geometricEps k:ℝ))
    (identify : ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L →
      L 1 = ∑' n,u n) (k : ℕ) :
    (probeOfGeometricSeries E u C q hC hq0 hq1 majorant center prefixError identify).hit k =
      rectangleHit (center k).1 (center k).2 (2*geometricEps k) := rfl

#print axioms enclosuresOfGeometricSeries
#print axioms probeOfGeometricSeries
#print axioms geometricProbe_hit
end OldestOpen.Khawwam
