import OldestOpen.Khawwam.InfinityTopology

open Filter Topology Set
open scoped OnePoint
namespace OldestOpen.Khawwam

def infinityClosedNeighborhood : Set (OnePoint ℝ) :=
  (OnePoint.some '' Ioo (-1 : ℝ) 1)ᶜ

theorem infinityClosedNeighborhood_closed : IsClosed infinityClosedNeighborhood :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Ioo).isClosed_compl

instance : CompactSpace infinityClosedNeighborhood :=
  isCompact_iff_compactSpace.mp infinityClosedNeighborhood_closed.isCompact

theorem infinityClosedNeighborhood_avoids_zero (p : infinityClosedNeighborhood) :
    (p : OnePoint ℝ) ≠ (0 : ℝ) := by
  intro h
  apply p.property
  exact ⟨0, by norm_num, h.symm⟩

noncomputable def restrictedReciprocal (p : infinityClosedNeighborhood) : ℝ :=
  reciprocalCoordinate p

theorem restrictedReciprocal_continuous : Continuous restrictedReciprocal := by
  apply continuousOn_iff_continuous_domRestrict.mp
  exact reciprocalCoordinate_continuousOn.mono
    (fun p hp => infinityClosedNeighborhood_avoids_zero ⟨p,hp⟩)

theorem restrictedReciprocal_injective : Function.Injective restrictedReciprocal := by
  intro p q h
  apply Subtype.ext
  exact reciprocalCoordinate_injOn (infinityClosedNeighborhood_avoids_zero p)
    (infinityClosedNeighborhood_avoids_zero q) h

/-- Compact-to-Hausdorff gives the previously missing continuous inverse on
this closed neighborhood, with its actual image as codomain. -/
noncomputable def reciprocalNeighborhoodHomeomorph :
    infinityClosedNeighborhood ≃ₜ Set.range restrictedReciprocal :=
  Continuous.homeoOfEquivCompactToT2
    (show Continuous (Equiv.ofInjective restrictedReciprocal restrictedReciprocal_injective) from
      restrictedReciprocal_continuous.subtype_mk _)

theorem infinityClosedNeighborhood_mem_nhds :
    infinityClosedNeighborhood ∈ 𝓝 (∞ : OnePoint ℝ) := by
  have ho : IsOpen (OnePoint.some '' Icc (-1 : ℝ) 1)ᶜ :=
    OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_Icc, isCompact_Icc⟩
  have hn := ho.mem_nhds (show (∞ : OnePoint ℝ) ∉ OnePoint.some '' Icc (-1 : ℝ) 1 by simp)
  apply Filter.mem_of_superset hn
  intro p hp h
  exact hp (Set.image_mono Ioo_subset_Icc_self h)

theorem reciprocalNeighborhood_image_contains_interval :
    Ioo (-1 : ℝ) 1 ⊆ Set.range restrictedReciprocal := by
  intro t ht
  by_cases hz : t = 0
  · subst t
    exact ⟨⟨∞, by simp [infinityClosedNeighborhood]⟩, rfl⟩
  · have hp : (OnePoint.some t⁻¹) ∈ infinityClosedNeighborhood := by
      intro h
      obtain ⟨y, hy, he⟩ := h
      have he' : y = t⁻¹ := OnePoint.coe_injective he
      subst y
      have hta : |t| < 1 := abs_lt.mpr ht
      have hia : |t⁻¹| < 1 := abs_lt.mpr hy
      have hm : |t| * |t⁻¹| = 1 := by
        rw [← abs_mul, mul_inv_cancel₀ hz, abs_one]
      have hh := mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hia.le)
      nlinarith
    refine ⟨⟨OnePoint.some t⁻¹, hp⟩, ?_⟩
    exact inv_inv t

/-- The secant slope has a removable singularity at an ordinary tangent pair. -/
theorem mordell_secant_regularized (B x₁ x₂ y₁ y₂ : ℝ)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + B)
    (hx : x₁ ≠ x₂) (hy : y₁ + y₂ ≠ 0) :
    (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (y₁ + y₂) := by
  apply (div_eq_div_iff (sub_ne_zero.mpr hx) hy).mpr
  nlinarith [h₁, h₂]

noncomputable def regularizedSlope (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (p.1.1 ^ 2 + p.1.1 * p.2.1 + p.2.1 ^ 2) / (p.1.2 + p.2.2)

theorem regularizedSlope_continuousAt (p : (ℝ × ℝ) × (ℝ × ℝ))
    (hy : p.1.2 + p.2.2 ≠ 0) : ContinuousAt regularizedSlope p := by
  change ContinuousAt (fun q => regularizedSlope q) p
  simp only [regularizedSlope]
  fun_prop (disch := assumption)

theorem mordell_slope_regularized (B x₁ x₂ y₁ y₂ : ℝ)
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + B)
    (hy : y₁ + y₂ ≠ 0) :
    (realShortCurve B).slope x₁ x₂ y₁ y₂ =
      (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (y₁ + y₂) := by
  by_cases hx : x₁ = x₂
  · subst x₂
    have hp : (y₁ - y₂) * (y₁ + y₂) = 0 := by nlinarith [h₁,h₂]
    have he : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hy)
    subst y₂
    have hop : y₁ ≠ -y₁ := by intro h; apply hy; linarith
    simp [WeierstrassCurve.Affine.slope, realShortCurve,
      WeierstrassCurve.Affine.negY, hop]; ring
  · rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    exact mordell_secant_regularized B x₁ x₂ y₁ y₂ h₁ h₂ hx hy

/-- Regularized coordinates cover both chord and ordinary tangent cases. -/
noncomputable def regularizedSum (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  ((realShortCurve B).addX p.1.1 p.2.1 (regularizedSlope p),
   (realShortCurve B).addY p.1.1 p.2.1 p.1.2 (regularizedSlope p))

theorem regularizedSum_continuousAt (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ))
    (hy : p.1.2 + p.2.2 ≠ 0) : ContinuousAt (regularizedSum B) p := by
  change ContinuousAt (fun q => regularizedSum B q) p
  simp only [regularizedSum, regularizedSlope, realShortCurve,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  fun_prop (disch := assumption)

theorem regularizedSum_eq_library (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ))
    (h₁ : p.1.2 ^ 2 = p.1.1 ^ 3 + B) (h₂ : p.2.2 ^ 2 = p.2.1 ^ 3 + B)
    (hy : p.1.2 + p.2.2 ≠ 0) : regularizedSum B p =
    ((realShortCurve B).addX p.1.1 p.2.1
      ((realShortCurve B).slope p.1.1 p.2.1 p.1.2 p.2.2),
     (realShortCurve B).addY p.1.1 p.2.1 p.1.2
      ((realShortCurve B).slope p.1.1 p.2.1 p.1.2 p.2.2)) := by
  rw [mordell_slope_regularized B _ _ _ _ h₁ h₂ hy]
  rfl

noncomputable def librarySumCoordinates (B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  ((realShortCurve B).addX p.1.1 p.2.1
    ((realShortCurve B).slope p.1.1 p.2.1 p.1.2 p.2.2),
   (realShortCurve B).addY p.1.1 p.2.1 p.1.2
    ((realShortCurve B).slope p.1.1 p.2.1 p.1.2 p.2.2))

/-- Joint chord/tangent limit on the curve, including coinciding points with
nonzero y-coordinate. Opposite-point and infinity cases are excluded. -/
theorem librarySumCoordinates_tendsto {α : Type*} {l : Filter α}
    (B : ℝ) (p : α → (ℝ × ℝ) × (ℝ × ℝ)) (q : (ℝ × ℝ) × (ℝ × ℝ))
    (hp : Tendsto p l (𝓝 q))
    (he₁ : ∀ᶠ a in l, (p a).1.2 ^ 2 = (p a).1.1 ^ 3 + B)
    (he₂ : ∀ᶠ a in l, (p a).2.2 ^ 2 = (p a).2.1 ^ 3 + B)
    (hq₁ : q.1.2 ^ 2 = q.1.1 ^ 3 + B) (hq₂ : q.2.2 ^ 2 = q.2.1 ^ 3 + B)
    (hy : q.1.2 + q.2.2 ≠ 0) :
    Tendsto (fun a => librarySumCoordinates B (p a)) l (𝓝 (librarySumCoordinates B q)) := by
  have hs : Tendsto (fun a => (p a).1.2 + (p a).2.2) l (𝓝 (q.1.2 + q.2.2)) :=
    (show Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2 + z.2.2) by
      fun_prop).continuousAt.tendsto.comp hp
  have hn : ∀ᶠ a in l, (p a).1.2 + (p a).2.2 ≠ 0 :=
    hs.eventually (eventually_ne_nhds hy)
  have ht := (regularizedSum_continuousAt B q hy).tendsto.comp hp
  have hq : regularizedSum B q = librarySumCoordinates B q :=
    regularizedSum_eq_library B q hq₁ hq₂ hy
  rw [hq] at ht
  apply ht.congr'
  filter_upwards [he₁, he₂, hn] with a h₁ h₂ hne
  exact regularizedSum_eq_library B (p a) h₁ h₂ hne

end OldestOpen.Khawwam

