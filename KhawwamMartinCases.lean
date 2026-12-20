import KhawwamMartin

/-!
An alternative entry point to the degree-one proof via the local cases
on pp. 4–5 of Martin. No classification result is assumed globally.
-/
namespace OldestOpen.Khawwam.Martin

def CharacterData (p s : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ p^s ∣ m ∧ TraceAt m

/-- These are conclusions one must obtain from local representation theory.
The indices only matter in the range threshold p ≤ e.
For p=3 the ramified case deliberately allows loss of one power. -/
inductive LocalCase (p e : ℕ) : Prop
  | principal (n : ℕ) (h : e = 2*n)
      (χ : CharacterData p (n-1-(if p = 2 then 1 else 0)))
  | unramified (n : ℕ) (h : e = 2*n)
      (χ : CharacterData p (n-1-(if p = 2 then 1 else 0)))
  | oddRamified (k : ℕ) (odd : p ≠ 2) (h : e = 2*k+1)
      (χ : CharacterData p k)
  | exceptionalThree (k : ℕ) (hp : p = 3) (h : e = 2*k+1)
      (χ : CharacterData p (k-1))
  | dyadicDiscTwo (k : ℕ) (hp : p = 2) (h : e = 2*k+2)
      (χ : CharacterData p (k-1))
  | dyadicDiscThree (k : ℕ) (hp : p = 2) (h : e = 2*k+3)
      (χ : CharacterData p k)
  | exceptionalTwo (hp : p = 2) (h : e ≤ 8)

theorem CharacterData.weaken {p r s : ℕ} (hc : CharacterData p s)
    (hle : r ≤ s) : CharacterData p r := by
  obtain ⟨m,hm,hdiv,ht⟩ := hc
  exact ⟨m,hm,dvd_trans (pow_dvd_pow p hle) hdiv,ht⟩

theorem LocalCase.extract {p e : ℕ} (hc : LocalCase p e)
    (h : threshold p ≤ e) : CharacterData p (depth p e) := by
  cases hc with
  | principal n he χ | unramified n he χ =>
    apply CharacterData.weaken χ
    unfold depth
    split_ifs <;> omega
  | oddRamified k hp he χ =>
    apply CharacterData.weaken χ
    unfold depth
    split_ifs <;> omega
  | exceptionalThree k hp he χ =>
    apply CharacterData.weaken χ
    subst p
    norm_num [depth] <;> omega
  | dyadicDiscTwo k hp he χ =>
    apply CharacterData.weaken χ
    subst p
    norm_num [depth] <;> omega
  | dyadicDiscThree k hp he χ =>
    apply CharacterData.weaken χ
    subst p
    norm_num [depth] <;> omega
  | exceptionalTwo hp he =>
    subst p
    norm_num [threshold] at h
    omega

theorem corollary22_cases {p e : ℕ} (hp : p.Prime)
    (loc : threshold p ≤ e → LocalCase p e) : e ≤ cap p := by
  by_contra! h
  have h0 := cap_lt_threshold_le p e h
  obtain ⟨m,hm,hdiv,ht⟩ := (loc h0).extract h0
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hdiv)
  exact (not_le.mpr (too_many hp h)) (hl.trans (trace_totient hm ht))

/-- Formulation with the coefficient field in place of a rational-number
witness. The witness is recovered from the integral Fourier expansion. -/
noncomputable def coeffField (a : ℕ → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range a)

theorem field_trace {a : ℕ → ℂ} (ha : ∀ n, ∃ q : ℚ, a n = (q:ℂ))
    {m : ℕ} (h : ∃ z : ℂ, IsPrimitiveRoot z m ∧ z + z⁻¹ ∈ coeffField a) :
    TraceAt m := by
  have hb : coeffField a ≤ ⊥ := by
    unfold coeffField
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    obtain ⟨q,hq⟩ := ha n
    rw [hq]
    exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem q
  obtain ⟨z,hz,ht⟩ := h
  have hh : z + z⁻¹ ∈ (⊥ : IntermediateField ℚ ℂ) := hb ht
  obtain ⟨q,hq⟩ := (IntermediateField.mem_bot.mp hh)
  exact ⟨z,hz,q,hq.symm⟩

#print axioms corollary22_cases
#print axioms field_trace
end OldestOpen.Khawwam.Martin
