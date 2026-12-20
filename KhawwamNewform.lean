import KhawwamMordell
import KhawwamAtlas
import KhawwamTwo
import KhawwamLevel
import OAI.NumberTheory.RankCircuits.XL.Classic.Finale

/-!
Specialization to the upstream minimal-level Hecke system. Prop21ForMordell
is discharged in KhawwamMordell using the translation argument.
It avoids requiring a level inequality, root number or exact conductor as input.
-/
namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.RankCircuits.XL.Classic
open OldestOpen.Khawwam.Martin
open CongruenceSubgroup UpperHalfPlane
noncomputable section

/-- Alternative input on the same minimal-level systems, using the case data. -/
def CasesForMordell : Prop :=
  ∀ (B : ℤ), B ≠ 0 → ∀ (A : Atlas), Matches (mordell B ℚ) A → A.Pervasive →
    ∀ (N : ℕ) [NeZero N] (f : Music), Music.Lead A N f → f ≠ 0 →
      ∀ p : ℕ, p.Prime → threshold p ≤ N.factorization p →
        LocalCase p (N.factorization p)

theorem normalized_rational [Sys.Euler] {A : Atlas} {N : ℕ} [NeZero N] {f : Music}
    (hf : Music.Lead A N f) (hne : f ≠ 0) (ha : A.Pervasive) (n : ℕ) :
    ∃ t : ℚ, normalizedNotes f n = (t:ℂ) := by
  refine ⟨(A.coeff n : ℚ), ?_⟩
  rw [normalizedNotes, hf.melody hne ha, mul_div_cancel_right₀ _ (hf.first hne ha)]
  push_cast
  <;> rfl

theorem martin_for_lead [Sys.Euler] (law : Prop21ForMordell ∨ CasesForMordell)
    {B : ℤ} (hn : B ≠ 0) {A : Atlas} (hm : Matches (mordell B ℚ) A)
    (ha : A.Pervasive) {N : ℕ} [NeZero N] {f : Music}
    (hf : Music.Lead A N f) (hne : f ≠ 0)
    (p : ℕ) (hp : p.Prime) : N.factorization p ≤ cap p := by
  rcases law with tr | cs
  · apply corollary22 hp
    intro h
    exact field_trace (normalized_rational hf hne ha)
      (tr B hn A hm ha N f hf hne p hp h)
  · exact corollary22_cases hp (cs B hn A hm ha N f hf hne p hp)

/-- A determinant equal to p forces good reduction in the matching Atlas. -/
theorem supports_level {B : ℤ} (hn : B ≠ 0) {A : Atlas}
    (hm : Matches (mordell B ℚ) A) {N : ℕ} (hs : A.StrongAt N)
    (p : ℕ) (hp : p.Prime) (hg : goodAt (core B) p = true) :
    N.factorization p = 0 := by
  let q : Nat.Primes := ⟨p,hp⟩
  have eq := (all_local B hn q).symm.trans (hm q)
  unfold expectedPoly Atlas.poly at eq
  have h2 := congrArg (fun P : Polynomial ℤ => P.coeff 2) eq
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h2
  have hdet : (p:ℤ) = A.det q := by simpa [q,detAt,hg] using h2
  apply (hs.good q).mp
  by_contra hb
  have hz : A.det q = 0 := by simp [Atlas.det,hb]
  exact hp.ne_zero (by exact_mod_cast hdet.trans hz)

/-- Pass from the strong cusp form to a weak realization with cutoff 0,
so that the upstream minimal-level selection theorem can be applied. -/
theorem strong_to_weak {A : Atlas} (hs : A.Strong) : A.WeakMod := by
  obtain ⟨N,hN⟩ := hs
  letI : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨f,hf,_⟩ := hN.cusp
  have hsub : Gamma N ≤ Gamma0 N := by
    intro g hg
    exact Gamma0_mem.mpr (Gamma_mem.mp hg).2.2.1
  let g : ModularForm (Gamma N) 2 := {
    toFun := f
    slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (Subgroup.map_mono hsub hγ)
    holo' := f.holo'
    bdd_at_cusps' := by
      intro c hc
      apply ModularFormClass.bdd_at_cusps f
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢ }
  refine ⟨0,N,hN.pos,g,?_⟩
  change Score f (fun n => (A.cut 0 n : ℂ))
  have he : (fun n => (A.cut 0 n : ℂ)) = (fun n => (A.coeff n : ℂ)) := by
    funext n
    rw [Atlas.cut, if_pos (rough_all n)]
  rw [he]
  exact hf

theorem exists_bounded_atlas [Sys.Euler] (law : Prop21ForMordell ∨ CasesForMordell)
    {B : ℤ} (hn : B ≠ 0) {A : Atlas} (hm : Matches (mordell B ℚ) A)
    (ha : A.Pervasive) (hs : A.Strong) :
    ∃ N, N ≤ broadBound B ∧ A.StrongAt N := by
  obtain ⟨N,hN,f,hf,hne⟩ := Music.lead (strong_to_weak hs)
  letI : NeZero N := hN
  have hs' := hf.strong hne ha
  have hd := level_divides hn hs'.pos (supports_level hn hm hs')
    (martin_for_lead law hn hm ha hf hne)
  exact ⟨N,Nat.le_of_dvd (broad_pos B) hd,hs'⟩

#print axioms normalized_rational
#print axioms martin_for_lead
#print axioms exists_bounded_atlas
end
end OldestOpen.Khawwam.Abel
