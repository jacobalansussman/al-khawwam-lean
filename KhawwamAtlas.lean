import KhawwamMatch
import KhawwamFactors
import KhawwamSplit
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence

/-!
Glue to the pinned OAI project. Cadence supplies the modular-form results,
not a numerical oracle. The API here is conditional on a numeric bound on a
suitable level. See also OAI's Classic.Completion and BSD.WeakBSD.
-/
namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open CongruenceSubgroup UpperHalfPlane MeasureTheory Set
open scoped Real
noncomputable section

/-- Only existence at a bounded level is needed, not an upper bound on
every possible level. Modularity alone omits this quantitative information. -/
def BoundedLevel (E : WeierstrassCurve ℚ) (D : ℕ) : Prop :=
  ∀ A : Atlas, Matches E A → A.Strong → ∃ N, N ≤ D ∧ A.StrongAt N

theorem coeff_eq_atlas {B : ℤ} {E : WeierstrassCurve ℚ} {A : Atlas}
    (hl : LocalMatch B E) (hm : Matches E A) : coeff B = A.coeff := by
  apply coeff_agrees B A.coeff A.coeff_zero A.coeff_one
  intro p hp m
  let q : Nat.Primes := ⟨p,hp⟩
  have eq := (hl q).symm.trans (hm q)
  unfold expectedPoly Atlas.poly at eq
  have h1 := congrArg (fun P : Polynomial ℤ => P.coeff 1) eq
  have h2 := congrArg (fun P : Polynomial ℤ => P.coeff 2) eq
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h1 h2
  have ht : traceAt (core B) p = A.trace q := by simpa using h1
  have hd : detAt (core B) p = A.det q := by simpa using h2
  rw [ht, hd]
  exact A.coeff_rec q m

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} {w : ℂ}

def gRay (f : CuspForm (Gamma0 N) 2) (t : ℝ) : ℂ :=
  f (Cadence.ray (2*π) t)

theorem ray_series {A : Atlas} (hs : Score f A.tune) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n => mode A.coeff n t) (gRay f t) := by
  have h := (hasSum_nat_add_iff' 1).2 (Cadence.score_ray hs ht)
  rw [Finset.sum_range_one, A.tune_zero, zero_mul, sub_zero] at h
  exact h

theorem ray_integrable (hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) :
    IntegrableOn (gRay f) (Ioi 0) := by
  have hn := NeZero.pos N
  have hd : 0 < √N := by positivity
  have hi := (f.holo'.continuous.comp_continuousOn
    (Cadence.ray_cont hd)).locallyIntegrableOn (μ := volume) measurableSet_Ioi
  let P : WeakFEPair ℂ :=
    ⟨fun x => f (Cadence.ray (√N) x), fun x => f (Cadence.ray (√N) x),
      2, w, 0, 0, hi, hi, by norm_num, hw, Cadence.ray_invert he,
      Cadence.rapid hd f, Cadence.rapid hd f⟩
  have hP : IsStrongFEPair P := ⟨rfl,rfl⟩
  have hc : MellinConvergent (fun t => f (Cadence.ray (√N) t)) 1 :=
    (hP.hasMellin 1).1
  have heq : (fun t => f (Cadence.ray (√N) ((√N / (2*π)) * t))) = gRay f := by
    funext t
    unfold gRay Cadence.ray
    rw [show √N / (2*π) * t / √N = t / (2*π) by field_simp]
  have h := (MellinConvergent.comp_mul_left
    (by positivity : (0:ℝ) < √N / (2*π))).2 hc
  rw [heq] at h
  simpa [MellinConvergent] using h

theorem ray_central (f : CuspForm (Gamma0 N) 2) :
    Cadence.plain f 1 = ∫ t in Ioi (0:ℝ), gRay f t := by
  have h := Cadence.plain_complete (f := f) (s := 1) (by simp)
  rw [Cadence.completed_scale, Complex.Gamma_one, mul_one] at h
  have hh := mul_left_cancel₀ (Cadence.scale_ne (N := N) 1) h
  simpa [mellin, gRay] using hh.symm

theorem ray_inversion (he : fricke N f = -w • (f : ℍ → ℂ)) (t : ℝ) (ht : 0<t) :
    (invScale N/t^2) • gRay f (invScale N/t) = w * gRay f t := by
  have hn := NeZero.pos N
  have hd : 0 < √N := by positivity
  let u : ℝ := (√N * t) / (2*π)
  have hu : 0 < u := by unfold u; positivity
  have he2 : (√N : ℝ)^2 = N := Real.sq_sqrt (by positivity)
  have h1 : Cadence.ray (√N) u = Cadence.ray (2*π) t := by
    unfold Cadence.ray
    rw [show u / √N = t / (2*π) by unfold u; field_simp]
  have h2 : Cadence.ray (√N) (1/u) = Cadence.ray (2*π) (invScale N/t) := by
    unfold Cadence.ray
    have h : 1/u / √N = (invScale N/t) / (2*π) := by
      unfold u invScale
      field_simp
      <;> rw [he2] <;> ring
    rw [h]
  have hu2 : (invScale N/t^2) * u^2 = 1 := by
    unfold u invScale
    rw [div_pow, mul_pow, he2]
    field_simp
    <;> ring
  have hh := Cadence.ray_invert he u hu
  rw [h1,h2,Real.rpow_two,smul_eq_mul] at hh
  have hc : ((invScale N / t^2 : ℝ) : ℂ) * ((u^2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hu2, Complex.ofReal_one]
  unfold gRay
  rw [hh, Complex.real_smul]
  calc
    _ = (((invScale N / t^2 : ℝ) : ℂ) * ((u^2 : ℝ) : ℂ)) *
      (w * f (Cadence.ray (2*π) t)) := by ring
    _ = _ := by rw [hc, one_mul]

theorem plain_official {E : WeierstrassCurve ℚ} {A : Atlas}
    (hm : Matches E A) (hs : Score f A.tune) (hw : w ≠ 0)
    (he : fricke N f = -w • (f : ℍ → ℂ)) :
    OAI.NumberTheory.EllipticRank.IsLFunction E (Cadence.plain f) := by
  refine ⟨Cadence.plain_diff (Cadence.fe hw he).1, ?_⟩
  intro s hσ
  rw [Cadence.plain_eq hs hσ]
  unfold OAI.NumberTheory.EllipticRank.localFactor
  unfold Matches at hm
  simp_rw [hm]
  exact A.euler hσ

theorem valid_of_atlas (main : OAI.NumberTheory.BSD.MainStatement)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic) {B : ℤ} {D : ℕ}
    (hl : LocalMatch B E) {A : Atlas} (hm : Matches E A)
    {M : ℕ} (hD : M ≤ D) (hn : A.StrongAt M) : Valid B D E := by
  letI : NeZero M := ⟨hn.pos.ne'⟩
  have hc := coeff_eq_atlas hl hm
  have hg : Growth A.coeff := A.coeff_growth
  refine ⟨by rw [hc]; exact hg, ?_⟩
  intro L hL
  obtain ⟨f,hs,he⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨s,hsign,heq⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      fricke M f = -s • (f : ℍ → ℂ) := by
    rcases he with he | he
    · exact ⟨-1, Or.inr rfl, by simpa using he⟩
    · exact ⟨1, Or.inl rfl, by simpa using he⟩
  have hne : s ≠ 0 := by rcases hsign with rfl | rfl <;> simp
  have hnrm : ‖s‖ ≤ 1 := by rcases hsign with rfl | rfl <;> simp
  have heL := officialLFunction_unique main E hE hL (plain_official hm hs hne heq)
  rw [heL, hc]
  exact split_of_ray hg hn.pos hD hnrm (ray_integrable hne heq)
    (ray_central f) (ray_series hs) (ray_inversion heq)

#print axioms coeff_eq_atlas
#print axioms valid_of_atlas
end
end OldestOpen.Khawwam.Abel
