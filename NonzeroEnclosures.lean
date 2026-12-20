import KhawwamNonzeroRace

namespace OldestOpen.Khawwam

def rectangleHit (a b r : ℚ) : Bool := decide (r < |a| ∨ r < |b|)

theorem component_nonzero (x : ℝ) (a r : ℚ)
    (bound : |x-(a:ℝ)| ≤ (r:ℝ)) (hit : r < |a|) : x ≠ 0 := by
  intro hx
  have hb : |(a:ℝ)| ≤ (r:ℝ) := by simpa [hx] using bound
  have hh : (r:ℝ) < |(a:ℝ)| := by exact_mod_cast hit
  linarith

theorem rectangle_sound (z : ℂ) (a b r : ℚ)
    (hr : |z.re-(a:ℝ)| ≤ (r:ℝ)) (hi : |z.im-(b:ℝ)| ≤ (r:ℝ))
    (hit : rectangleHit a b r = true) : z ≠ 0 := by
  have h : r < |a| ∨ r < |b| := of_decide_eq_true hit
  intro hz
  rcases h with h|h
  · exact component_nonzero z.re a r hr h (by simp [hz])
  · exact component_nonzero z.im b r hi h (by simp [hz])

theorem component_eventually (x : ℝ) (a r : ℕ → ℚ)
    (bound : ∀ k, |x-(a k:ℝ)| ≤ (r k:ℝ))
    (shrink : ∀ e : ℝ, 0<e → ∃ k, (r k:ℝ)<e)
    (hx : x ≠ 0) : ∃ k, r k < |a k| := by
  obtain ⟨k,hk⟩ := shrink (|x|/2) (half_pos (abs_pos.mpr hx))
  have ht : |x| ≤ |x-(a k:ℝ)| + |(a k:ℝ)| := by
    calc
      |x| = |(x-(a k:ℝ))+(a k:ℝ)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hb := bound k
  have hh : (r k:ℝ) < |(a k:ℝ)| := by linarith
  exact ⟨k,by exact_mod_cast hh⟩

/-- Rational data are supplied programs, not selected from existence of a continuation. -/
structure OfficialCentralEnclosures (E : WeierstrassCurve ℚ) where
  realCenter : ℕ → ℚ
  imagCenter : ℕ → ℚ
  radius : ℕ → ℚ
  radius_nonneg : ∀ k, 0 ≤ radius k
  encloses : ∀ L : ℂ → ℂ, OAI.NumberTheory.EllipticRank.IsLFunction E L →
    ∀ k, |(L 1).re-(realCenter k:ℝ)| ≤ (radius k:ℝ) ∧
      |(L 1).im-(imagCenter k:ℝ)| ≤ (radius k:ℝ)
  shrinks : ∀ e : ℝ, 0<e → ∃ k, (radius k:ℝ)<e

def OfficialCentralEnclosures.toProbe {E : WeierstrassCurve ℚ}
    (c : OfficialCentralEnclosures E) : OfficialCentralNonzeroProbe E where
  hit k := rectangleHit (c.realCenter k) (c.imagCenter k) (c.radius k)
  sound L hL k hk := rectangle_sound (L 1) _ _ _ (c.encloses L hL k).1
    (c.encloses L hL k).2 hk
  complete L hL hn := by
    by_cases hr : (L 1).re = 0
    · have hi : (L 1).im ≠ 0 := by
        intro hi
        exact hn (Complex.ext (by simpa using hr) (by simpa using hi))
      obtain ⟨k,hk⟩ := component_eventually (L 1).im c.imagCenter c.radius
        (fun k => (c.encloses L hL k).2) c.shrinks hi
      exact ⟨k, by simp only [rectangleHit,decide_eq_true_eq]; exact Or.inr hk⟩
    · obtain ⟨k,hk⟩ := component_eventually (L 1).re c.realCenter c.radius
        (fun k => (c.encloses L hL k).1) c.shrinks hr
      exact ⟨k, by simp only [rectangleHit,decide_eq_true_eq]; exact Or.inl hk⟩

#eval rectangleHit 0 0 1
#eval rectangleHit (3/2) 0 (1/2)
#eval rectangleHit 0 (-2) (1/4)
#print axioms OfficialCentralEnclosures.toProbe
end OldestOpen.Khawwam
