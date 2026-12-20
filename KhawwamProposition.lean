import KhawwamDyadic
import KhawwamMartinCases

/-!
The degree-one specialization of Kimball Martin, arXiv:2302.13127v4,
Proposition 2.1, for the minimal-level systems in the Pervasive Atlas API.
We first prove the level bound by translations. The only admissible orders
in the trace conclusion are then 1 and 3. No use of corollary22 in the proof.
-/
noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open Classic OldestOpen.Khawwam.Martin
variable {N : ℕ} [NeZero N] {f : Music} {A : Atlas}

theorem sharp_cap [Sys.Euler] (ha : A.Pervasive)
    (hf : Music.Lead A N f) (hn : f ≠ 0) (p : ℕ) (hp : p.Prime) :
    N.factorization p ≤ cap p := by
  by_cases h : p = 2
  · subst p
    exact Two.dyadic ha hf hn
  simpa [orbitCap,cap,h] using conductor_cap ha hf hn p hp

theorem cube_trace (K : IntermediateField ℚ ℂ) :
    ∃ z : ℂ, IsPrimitiveRoot z 3 ∧ z + z⁻¹ ∈ K := by
  let z := psi 3 1
  have hz : IsPrimitiveRoot z 3 := prim_psi 3
  have he : z^3 = 1 := hz.pow_eq_one
  have h1 : z-1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by decide))
  have h2 : z^2+z+1 = 0 := by
    apply mul_left_cancel₀ h1
    linear_combination he
  have hi : z^2 = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ,he])
  refine ⟨z,hz,?_⟩
  rw [← hi,add_comm,eq_neg_of_add_eq_zero_left h2]
  exact K.neg_mem K.one_mem

theorem trace_of_cap (K : IntermediateField ℚ ℂ) {p e : ℕ}
    (hc : e ≤ cap p) (h : threshold p ≤ e) :
    ∃ z : ℂ, IsPrimitiveRoot z (p^depth p e) ∧ z + z⁻¹ ∈ K := by
  by_cases h2 : p = 2
  · subst p
    norm_num [threshold,cap] at hc h
    omega
  by_cases h3 : p = 3
  · subst p
    norm_num [threshold,cap] at hc h
    have he : e = 3 ∨ e = 4 ∨ e = 5 := by omega
    rcases he with rfl|rfl|rfl
    · exact ⟨1, IsPrimitiveRoot.one_right_iff.mpr rfl, K.add_mem K.one_mem (K.inv_mem K.one_mem)⟩
    · exact cube_trace K
    · exact cube_trace K
  simp [threshold,cap,h2,h3] at hc h
  omega

theorem proposition21 [Sys.Euler] (ha : A.Pervasive)
    (hf : Music.Lead A N f) (hn : f ≠ 0) (p : ℕ) (hp : p.Prime)
    (h : threshold p ≤ N.factorization p) :
    ∃ z : ℂ, IsPrimitiveRoot z (p^depth p (N.factorization p)) ∧
      z + z⁻¹ ∈ coeffField (fun n => Music.note n f / Music.note 1 f) :=
  trace_of_cap _ (sharp_cap ha hf hn p hp) h

#check proposition21
#print axioms sharp_cap
#print axioms proposition21
end OldestOpen.Khawwam.Orbit
