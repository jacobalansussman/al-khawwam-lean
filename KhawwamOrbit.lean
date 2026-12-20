import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The finite translation calculation. The two coordinates are ordered.
No assumption of commutation of the two families is used in 'sector'. -/
noncomputable section
namespace OldestOpen.Khawwam.Orbit
variable {d : ℕ} [NeZero d] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (ψ : AddChar (ZMod d) ℂ) (F : (ZMod d) → (ZMod d) → V)

def part (a y : (ZMod d)) : V := ∑ x : (ZMod d), ψ (x * (-a)) • F x y

def diagonal (s : (ZMod d)) : V := ∑ a : (ZMod d), part ψ F a (a*s)

def project (U : (ZMod d) → V →ₗ[ℂ] V) (b : (ZMod d)) : V →ₗ[ℂ] V :=
  ∑ z : (ZMod d), ψ (z * (-b)) • U z

theorem project_apply (U : (ZMod d) → V →ₗ[ℂ] V) (b : (ZMod d)) (v : V) :
    project ψ U b v = ∑ z : (ZMod d), ψ (z * (-b)) • U z v := by
  simp [project, LinearMap.sum_apply]

variable {ψ F} {U : (ZMod d) → V →ₗ[ℂ] V}

theorem translate (hU : ∀ z x y, U z (F x y) = F (z+x) y) (a y z : (ZMod d)) :
    U z (part ψ F a y) = ψ (z*a) • part ψ F a y := by
  unfold part
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_bijective _ (AddGroup.addLeft_bijective z) _ _ fun x => ?_
  rw [map_smul, hU, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem orthogonal (hψ : ψ.IsPrimitive) (hU : ∀ z x y, U z (F x y) = F (z+x) y)
    (a b y : (ZMod d)) : project ψ U b (part ψ F a y) =
      if a = b then (d : ℂ) • part ψ F a y else 0 := by
  rw [project_apply]
  simp_rw [translate hU, smul_smul, ← AddChar.map_add_eq_mul, ← mul_add,
    neg_add_eq_sub, ← Finset.sum_smul, AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
  split <;> simp

theorem sector (hψ : ψ.IsPrimitive) (hU : ∀ z x y, U z (F x y) = F (z+x) y)
    (s b : (ZMod d)) (c : ℂ) (hc : diagonal ψ F s = c • F 0 0) :
    (d : ℂ) • part ψ F b (b*s) = c • part ψ F b 0 := by
  have h := congrArg (project ψ U b) hc
  unfold diagonal at h
  rw [map_sum, map_smul] at h
  simp_rw [orthogonal hψ hU] at h
  simpa [project_apply, hU, part] using h

/-- Conjugation by a level element permutes the terms of the double sum. -/
theorem diagonal_fixed (g : V →ₗ[ℂ] V) (r : (ZMod d)ˣ)
    (hg : ∀ x y, g (F x y) = F (↑r*x) (↑r⁻¹*y)) (s : (ZMod d)) :
    g (diagonal ψ F s) = diagonal ψ F s := by
  unfold diagonal part
  rw [map_sum]
  refine Fintype.sum_bijective _ ((r⁻¹).mulLeft).bijective
    _ _ fun a => ?_
  rw [map_sum]
  refine Fintype.sum_bijective _ (r.mulLeft).bijective
    _ _ fun x => ?_
  change g (_ • F x _) = ψ ((↑r*x) * -(↑r⁻¹*a)) • F (↑r*x) (↑r⁻¹*a*s)
  rw [map_smul, hg, mul_assoc (↑r⁻¹ : (ZMod d)) a s, mul_neg, mul_neg, mul_mul_mul_comm,
    Units.mul_inv, one_mul]

theorem commute_part (L : (ZMod d) → V →ₗ[ℂ] V)
    (hL : ∀ y x, L y (F x 0) = F x y) (y a : (ZMod d)) :
    L y (part ψ F a 0) = part ψ F a y := by
  simp [part, map_sum, hL]

/-- An eigenline, obtained from one torus-invariant vector at s = 1. -/
theorem eigen (hψ : ψ.IsPrimitive) (hU : ∀ z x y, U z (F x y) = F (z+x) y)
    (L : (ZMod d) → V →ₗ[ℂ] V) (hL : ∀ y x, L y (F x 0) = F x y)
    (hs : ∃ c : ℂ, diagonal ψ F 1 = c • F 0 0) :
    ∃ z : ℂ, L 1 (part ψ F 1 0) = z • part ψ F 1 0 := by
  obtain ⟨c,hc⟩ := hs
  have hh := sector hψ hU 1 1 c hc
  rw [one_mul] at hh
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  refine ⟨(d : ℂ)⁻¹*c, ?_⟩
  rw [commute_part L hL, mul_smul, ← hh, inv_smul_smul₀ hd]

#print axioms sector
#print axioms eigen
end OldestOpen.Khawwam.Orbit
