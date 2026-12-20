import Mathlib
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OAI.NumberTheory.EllipticRank.Statement
import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas
import OAI.NumberTheory.RankCircuits.XL.Classic.Debut
import OAI.NumberTheory.RankCircuits.XL.Classic.Finale
import OAI.NumberTheory.RankCircuits.XL.Classic.Mirror
import OAI.NumberTheory.RankCircuits.XL.North.Prime
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Galois
/-! Combined copy of the 22 local modules in the prop21 target.
Check this file separately from the modular distribution. -/

/- Source file KhawwamCurve.lean -/
section

namespace OldestOpen.Khawwam.Abel
def mordell (B : ℤ) (K : Type*) [Field K] : WeierstrassCurve K :=
  ⟨0,0,0,0,B⟩

end OldestOpen.Khawwam.Abel
end

/- Source file KhawwamMatch.lean -/
section

namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL
open Classic
def Matches (E : WeierstrassCurve ℚ) (A : Atlas) : Prop :=
  ∀ p : Nat.Primes, (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) =
    A.poly p

end OldestOpen.Khawwam.Abel
end

/- Source file KhawwamMoves.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic
open Nat (Primes)

variable {q : Primes} {N D T : ℕ} [NeZero N]

theorem flag_dvd (q : Primes) (N : ℕ) [NeZero N] (k : Kq q) :
    k ∈ Level.gamma0 N q ↔ (N : ℤ_[q]) ∣ k.c := by
  let e := N.factorization q.val
  have hd := (q.property.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr (le_refl e)
  obtain ⟨b,hb⟩ := hd
  have hu : IsUnit (b : ℤ_[q]) := by
    apply (padic_isUnit_natCast q b).mpr
    intro h
    have ht : q.val^(e+1) ∣ N := by
      rw [hb,pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    exact (Nat.not_succ_le_self e)
      ((q.property.pow_dvd_iff_le_factorization (NeZero.ne N)).mp ht)
  rw [Level.gamma0_apply, mem_flag, residue_eq_zero_iff]
  change (q.val : ℤ_[q])^e ∣ k.c ↔ (N : ℤ_[q]) ∣ k.c
  conv_rhs => rw [hb, Nat.cast_mul, Nat.cast_pow]
  exact (associated_mul_unit_right _ _ hu).dvd_iff_dvd_left

def ux (D : ℕ) (x : ℤ) := irat (QG.upper (-(x:ℚ)/D))
def ly (D T : ℕ) (y : ℤ) := irat (QG.lower (-(D:ℚ)*T*y))
def xy (D T : ℕ) (x y : ℤ) := ux D x * ly D T y

theorem lift_upper (k : Kq q) (w D T x X : ℤ_[q]) (hd : (D : ℚ_[q]) ≠ 0)
    (hc : k.c = D^2*T*w) (hx : D ∣ k.a*x-k.d*X) :
    ∃ l : Kq q, l.c = k.c ∧ D ∣ l.a-k.a ∧ D ∣ l.d-k.d ∧
      kin q k * GL2.upper (-(x:ℚ_[q])/D) =
      GL2.upper (-(X:ℚ_[q])/D) * kin q l := by
  obtain ⟨v,hv⟩ := hx
  let l : Kq q := ⟨k.a+X*D*T*w,k.b-v-x*X*T*w,k.c,k.d-x*D*T*w,by
    convert k.unit using 1
    rw [hc]
    linear_combination -D*T*w*hv⟩
  refine ⟨l,rfl,⟨X*T*w,by dsimp [l]; ring⟩,⟨-x*T*w,by dsimp [l]; ring⟩,?_⟩
  have hv' := congrArg (fun a : ℤ_[q] => (a : ℚ_[q])) hv
  push_cast at hv'
  ext <;> simp [l,hc] <;> field_simp <;> first | ring1 | linear_combination -hv'

theorem lift_lower (k : Kq q) (w D T y Y : ℤ_[q])
    (hc : k.c = D^2*T*w) (hy : D ∣ k.d*y-k.a*Y) :
    ∃ l : Kq q, D^2*T ∣ l.c ∧
      kin q k * GL2.lower (-(D:ℚ_[q])*T*y) =
      GL2.lower (-(D:ℚ_[q])*T*Y) * kin q l := by
  obtain ⟨v,hv⟩ := hy
  let l : Kq q := ⟨k.a-k.b*D*T*y,k.b,k.c-D^2*T*(v+T*k.b*y*Y),k.d+k.b*D*T*Y,by
    convert k.unit using 1
    linear_combination -k.b*D*T*hv⟩
  refine ⟨l,⟨w-(v+T*k.b*y*Y),by dsimp [l]; rw [hc]; ring⟩,?_⟩
  have hv' := congrArg (fun a : ℤ_[q] => (a : ℚ_[q])) hv
  push_cast at hv'
  ext <;> simp [l,hc] <;> first | ring1 | linear_combination -(D:ℚ_[q])*T*hv'

theorem local_move (hN : N = D^2*T) (k : Kq q) (hk : k ∈ Level.gamma0 N q)
    (x X y Y : ℤ) (hx : (D : ℤ_[q]) ∣ k.a*x-k.d*X)
    (hy : (D : ℤ_[q]) ∣ k.d*y-k.a*Y) :
    ∃ l ∈ Level.gamma0 N q, kin q k * evG q (xy D T x y) =
      evG q (xy D T X Y) * kin q l := by
  have hn := NeZero.ne N
  have hd : (D : ℚ_[q]) ≠ 0 := by
    exact_mod_cast (show D ≠ 0 by intro h; simp [hN,h] at hn)
  rw [flag_dvd, hN, Nat.cast_mul, Nat.cast_pow] at hk
  obtain ⟨w,hw⟩ := hk
  obtain ⟨l,hl,⟨a,ha⟩,⟨b,hb⟩,hu⟩ := lift_upper k w D T x X (by simpa using hd) hw hx
  have hy' : (D : ℤ_[q]) ∣ l.d*y-l.a*Y := by
    obtain ⟨v,hv⟩ := hy
    exact ⟨v+b*y-a*Y,by linear_combination hv + y*hb - Y*ha⟩
  obtain ⟨m,hm,he⟩ := lift_lower l w D T y Y (hl.trans hw) hy'
  refine ⟨m,(flag_dvd ..).mpr (by rw [hN,Nat.cast_mul,Nat.cast_pow]; exact hm),?_⟩
  push_cast at hu he
  simp only [xy,ux,ly,map_mul,evG_irat,qrat_upper,qrat_lower]
  push_cast
  rw [← mul_assoc, hu, mul_assoc, he, ← mul_assoc (GL2.upper _) (GL2.lower _) (kin q m)]

end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamOrbit.lean -/
section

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

end
end

/- Source file KhawwamCovariance.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic
open Nat (Primes)
variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

theorem local_dvd (q : Primes) (D : ℕ) [NeZero D] (x : ℤ_[q]) :
    (q.val:ℤ_[q])^(D.factorization q.val) ∣ x ↔ (D : ℤ_[q]) ∣ x := by
  have h := flag_dvd q D (GL2.lower x)
  rwa [Level.gamma0_apply, mem_flag, residue_eq_zero_iff] at h

theorem lift_dvd (a b : ZHat) (x X : ℤ)
    (h : ZHat.res D a * x = ZHat.res D b * X) (q : Primes) :
    (D : ℤ_[q]) ∣ a q*x-b q*X := by
  apply (local_dvd q D _).mp
  apply (residue_eq_iff ..).mp
  have hh : ZHat.res D (a*x) = ZHat.res D (b*X) := by simpa using h
  exact (ZHat.res_eq_iff D _ _).mp hh q

theorem move (hN : N = D^2*T) (hf : Music.Flagged N f) (k : KA)
    (hk : k ∈ (Level.gamma0 N).ka) (x X y Y : ℤ)
    (hx : (KA.res D k).a*x = (KA.res D k).d*X)
    (hy : (KA.res D k).d*y = (KA.res D k).a*Y) :
    ig k • (xy D T x y • f) = xy D T X Y • f := by
  choose l hl he using fun q : Primes => local_move hN (k q) ((Level.mem_ka ..).mp hk q)
    x X y Y (lift_dvd (KA.pack k).a (KA.pack k).d x X hx q)
    (lift_dvd (KA.pack k).d (KA.pack k).a y Y hy q)
  have hm : ig k * xy D T x y = xy D T X Y * ig l := by
    apply GA.ext
    intro q
    rw [map_mul, map_mul,evG_ig,evG_ig]
    exact he q
  rw [← mul_smul, hm, mul_smul, hf.eq_ig ((Level.mem_ka ..).mpr hl)]

theorem congr_xy (hN : N = D^2*T) (hf : Music.Flagged N f) (x X y Y : ℤ)
    (hx : (x : ZMod D) = X) (hy : (y : ZMod D) = Y) :
    xy D T x y • f = xy D T X Y • f := by
  simpa using move hN hf 1 (Subgroup.one_mem _) x X y Y (by simpa) (by simpa)

def tile (D T : ℕ) (f : Music) (x y : ZMod D) := xy D T x.val y.val • f

def act (g : GA) : Music →ₗ[ℂ] Music where
  toFun f := g • f
  map_add' _ _ := smul_add .. 
  map_smul' c f := smul_comm g c f

theorem tile_move (hN : N = D^2*T) (hf : Music.Flagged N f) (k : KA)
    (hk : k ∈ (Level.gamma0 N).ka) :
    ∃ r : (ZMod D)ˣ, ∀ x y : ZMod D, act (ig k) (tile D T f x y) =
      tile D T f (↑r*x) (↑r⁻¹*y) := by
  have hd : D ∣ N := by rw [hN,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hc := (Level.mem_gamma0 D k).mp
    (Level.ka_mono (Level.gamma0_anti (NeZero.ne N) hd) hk)
  have hu := (KA.res D k).unit
  rw [hc,mul_zero,sub_zero,IsUnit.mul_iff] at hu
  obtain ⟨a,ha⟩ := hu.1
  obtain ⟨b,hb⟩ := hu.2
  refine ⟨a*b⁻¹,fun x y => move hN hf k hk _ _ _ _ ?_ ?_⟩
  · simp only [Int.cast_natCast,ZMod.natCast_zmod_val,← ha,← hb,Units.val_mul]
    rw [← mul_assoc, mul_left_comm (↑b : ZMod D),Units.mul_inv,mul_one]
  · simp only [Int.cast_natCast,ZMod.natCast_zmod_val,← ha,← hb,mul_inv_rev,inv_inv,Units.val_mul]
    rw [← mul_assoc,mul_left_comm (↑a : ZMod D),Units.mul_inv,mul_one]

theorem ux_add (D : ℕ) (x y : ℤ) : ux D (x+y) = ux D x * ux D y := by
  unfold ux
  rw [← map_mul, ← QG.upper_add,Int.cast_add,neg_add,add_div]

theorem ly_add (D T : ℕ) (x y : ℤ) : ly D T (x+y) = ly D T x * ly D T y := by
  unfold ly
  rw [← map_mul, ← QG.lower_add,Int.cast_add,mul_add]

@[simp] theorem ux_zero (D : ℕ) : ux D 0 = 1 := by
  simpa only [zero_add,eq_comm] using (mul_left_cancel
    (show ux D 0 * ux D 0 = ux D 0 * 1 by rw [← ux_add,zero_add,mul_one]))

@[simp] theorem ly_zero (D T : ℕ) : ly D T 0 = 1 :=
  mul_left_cancel (show ly D T 0 * ly D T 0 = ly D T 0 * 1 by rw [← ly_add,zero_add,mul_one])

theorem tile_upper (hN : N = D^2*T) (hf : Music.Flagged N f)
    (z x y : ZMod D) : act (ux D z.val) (tile D T f x y) = tile D T f (z+x) y := by
  change ux D _ • (xy D T _ _ • f) = _
  rw [← mul_smul,xy,← mul_assoc,← ux_add]
  apply congr_xy hN hf <;> simp

theorem scalar [Sys.Euler] (ha : A.Pervasive) (hf : Music.Lead A N f)
    (hne : f ≠ 0) {g : Music} (hg : Music.Flagged N g) (hr : Music.Riff A g) :
    ∃ c : ℂ, g = c • f := by
  by_cases h : g = 0
  · exact ⟨0,by simp [h]⟩
  have hl : Music.Lead A N g := ⟨hg,hr,hf.min⟩
  refine ⟨Music.note 1 g / Music.note 1 f, Music.unique hg.sheet (hf.level.sheet.smul _) ?_⟩
  intro n _
  rw [map_smul,smul_eq_mul,hl.melody h ha,hf.melody hne ha n]
  field_simp [hf.first hne ha]

theorem diagonal_line [Sys.Euler] (hN : N = D^2*T) (ha : A.Pervasive)
    (hf : Music.Lead A N f) (hne : f ≠ 0) (ψ : AddChar (ZMod D) ℂ) (s : ZMod D) :
    ∃ c : ℂ, diagonal ψ (tile D T f) s = c • tile D T f 0 0 := by
  have hz : tile D T f 0 0 = f := by simp [tile,xy]
  rw [hz]
  apply scalar ha hf hne
  · apply Fixed.of_eq_ig
    intro k hk
    obtain ⟨r,hr⟩ := tile_move hN hf.level k hk
    exact diagonal_fixed (act (ig k)) r hr s
  · unfold diagonal part
    refine Finset.sum_induction _ _ (fun _ _ => Music.Riff.add) Music.Riff.zero fun i _ => ?_
    refine Finset.sum_induction _ _ (fun _ _ => Music.Riff.add) Music.Riff.zero fun j _ => ?_
    exact (hf.riff.move _).smul _

#print axioms diagonal_line
end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamDescent.lean -/
section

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

end
end

/- Source file KhawwamPitch.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open Auto Classic CongruenceSubgroup ModularForm UpperHalfPlane
open scoped Real MatrixGroups

variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

def psi (D : ℕ) [NeZero D] : AddChar (ZMod D) ℂ :=
  AddChar.zmodChar D (Complex.isPrimitiveRoot_exp D (NeZero.ne D)).pow_eq_one

theorem psi_prim : (psi D).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root D (Complex.isPrimitiveRoot_exp D (NeZero.ne D))

theorem shift_note (hf : Music.Flagged N f) (x : ZMod D) (n : ℕ) :
    Music.note n (ux D x.val • f) = Music.note n f * psi D (x*n) := by
  let b := (x.val:ℚ)/D
  have hq : QG.upper (-(x.val:ℚ)/D) = (QG.upper b)⁻¹ := by
    apply QG.ext
    simp [b,neg_div,GL2.upper_neg]
  have hr : rational (QG.upper b) = Umat b := by
    apply Units.ext
    rw [rational_val, Umat, val_B (by norm_num : (0:ℚ) < 1*1)]
    rfl
  have he : ((ux D x.val • f) 1).val = (f 1).val ∣[(2:ℤ)] (Umat b) := by
    change (f (1 * ux D (↑x.val)) ).val = _
    simp only [ux,Int.cast_natCast,hq,one_mul]
    rw [← mul_one (irat _),Sect.equiv,Tone.val_inv_smul,hr]
  have hx : Complex.exp (2*π*Complex.I*b) = psi D x := by
    unfold psi
    rw [AddChar.zmodChar_apply,← Complex.exp_nat_mul]
    congr 1
    dsimp [b]
    push_cast
    ring
  have hs : Score ((ux D x.val • f) 1).val
      (fun i => Music.notes f i * Complex.exp (2*π*Complex.I*b)^i) := he.symm ▸ hf.sheet.score.shift b
  rw [Music.note_eq,Music.notes_apply,Tone.plays hs]
  change Music.note n f * _ = _
  rw [hx,mul_comm x,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]

abbrev line (D T : ℕ) [NeZero D] (f : Music) := part (psi D) (tile D T f) 1 0

theorem line_note (hf : Music.Flagged N f) (T : ℕ) (n : ℕ) :
    Music.note n (line D T f) =
      (if (n : ZMod D) = 1 then (D:ℂ) else 0) * Music.note n f := by
  unfold line part
  rw [map_sum]
  have hh (x : ZMod D) : Music.note n (psi D (x * -1) • tile D T f x 0) =
      psi D (x*((n:ZMod D)-1)) * Music.note n f := by
    simp only [tile,xy,ZMod.val_zero,Nat.cast_zero,ly_zero,mul_one,map_smul,smul_eq_mul,
      shift_note hf]
    rw [mul_comm (Music.note n f),← mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hh]
  rw [← Finset.sum_mul,AddChar.sum_mulShift _ psi_prim, ZMod.card]
  simp [sub_eq_zero,apply_ite Nat.cast]

theorem line_at (hN : N = D^2*T) (hf : Music.Flagged N f) :
    (line D T f 1).At (Gamma1 N) := by
  rw [Tone.at_iff]
  intro γ hγ
  have hg : sgK γ ∈ (Level.gamma0 N).ka :=
    Level.ka_mono (Level.gamma1_le_gamma0 N) ((sgK_mem_gamma1 N γ).mpr hγ)
  have hd : D ∣ N := by rw [hN,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hc := (Gamma1_mem ..).mp hγ
  have ha : (KA.res D (sgK γ)).a = 1 := by
    rw [res_sgK,sg_a, ← map_intCast (ZMod.castHom hd (ZMod D)), hc.1, map_one]
  have hb : (KA.res D (sgK γ)).d = 1 := by
    rw [res_sgK,sg_d, ← map_intCast (ZMod.castHom hd (ZMod D)), hc.2.1, map_one]
  have he : ig (sgK γ) • line D T f = line D T f := by
    unfold line part
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_comm (ig _)]
    simp only [tile,ZMod.val_zero,Nat.cast_zero]
    exact congrArg (_ • ·) (move hN hf (sgK γ) hg x.val x.val 0 0 (by rw [ha,hb]) (by simp))
  rw [← Sect.equiv,irat_sgQ,mul_one,← one_mul (ig _),← Sect.shift_apply,he]

theorem line_cusp (hf : Music.Cusp f) : Music.Cusp (line D T f) :=
  Music.Cusp.sum _ (fun _ _ => (hf.move _).smul _)

theorem line_nonzero [Sys.Euler] (ha : A.Pervasive) (hf : Music.Lead A N f)
    (hn : f ≠ 0) (hN : N = D^2*T) : (line D T f 1).val ≠ 0 := by
  intro h
  have hz := line_note (D:=D) hf.level T 1
  have ht : line D T f 1 = 0 := Tone.val_inj (h.trans (map_zero Tone.val).symm)
  rw [Music.note_eq,Music.notes_apply,ht,map_zero] at hz
  exact (mul_ne_zero (by exact_mod_cast NeZero.ne D : (D:ℂ) ≠ 0) (hf.first hn ha))
    (by simpa using hz.symm)

theorem ly_eval (g : Music) (D T : ℕ) :
    ((ly D T 1 • g) 1).val = (g 1).val ∣[Weight.wt 0] (shear ((D:ℤ)*T)) := by
  have hq : QG.lower (-(D:ℚ)*T*(↑(1:ℤ))) = (sgQ (shear ((D:ℤ)*T)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    let γ := shear ((D:ℤ)*T)
    change QG.lower _ * sgQ γ = 1
    ext <;> simp <;> simp [γ,shear] <;> ring
  change (g (1 * ly D T 1)).val = _
  rw [one_mul, ly, hq, ← mul_one (irat _), Sect.equiv,Tone.val_inv_sgQ]
  rfl

end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamCommute.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic CongruenceSubgroup
open scoped MatrixGroups

variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music}

theorem exchange (hN : N = D^2*T) (hf : Music.Flagged N f)
    (x X y Y : ℤ)
    (hx : (D : ℤ) ∣ X+T*x*X*y-x)
    (hy : (D : ℤ) ∣ Y*(1-T*X*y)-y) :
    ly D T y • ux D x • f = xy D T X Y • f := by
  obtain ⟨B,hB⟩ := hx
  obtain ⟨C,hC⟩ := hy
  let γ : SG := ⟨!![1-T*X*y,B;(D:ℤ)^2*T*C,1+T*x*y+D*T*Y*B],by
    simp only [Matrix.det_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.of_apply]
    linear_combination -(T:ℤ)*y*hB + D*T*B*hC⟩
  have hm : γ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change (((D:ℤ)^2*T*C : ℤ) : ZMod N) = 0
    rw [← Int.natCast_pow, ← Int.natCast_mul, ← hN, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self,zero_mul]
  have hp : (D:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hb := congrArg (fun x : ℤ => (x:ℚ)) hB
  have hc := congrArg (fun x : ℤ => (x:ℚ)) hC
  push_cast at hb hc
  have hg : ly D T y * ux D x = xy D T X Y * irat (sgQ γ) := by
    simp only [xy,ux,ly,← map_mul]
    congr 1
    apply QG.ext
    ext <;> simp <;> simp [γ] <;> field_simp <;>
      first | ring1 | linear_combination (D:ℚ)*T*hc | linear_combination hb |
        linear_combination (T:ℚ)*hc | linear_combination -(T:ℚ)*X*hc
  rw [← mul_smul,hg,mul_smul,irat_sgQ,hf.eq_ig ((sgK_mem_gamma0 N γ).mpr hm)]

theorem commute (hN : N = D^2*T) (ht : D ∣ T) (hf : Music.Flagged N f)
    (y x : ZMod D) : act (ly D T y.val) (tile D T f x 0) = tile D T f x y := by
  have hd : (D:ℤ) ∣ T := by exact_mod_cast ht
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,tile,xy,ZMod.val_zero,Nat.cast_zero,
    ly_zero,mul_one]
  apply exchange hN hf
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
  · rw [mul_sub,mul_one,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)

end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamLastTrace.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic
open Nat (Primes)
variable {N D T : ℕ} [NeZero N] {f : Music} {A : Atlas}

theorem ly_ig (D T : ℕ) (y : ℤ) :
    ly D T y = ig (fun q : Primes => GL2.lower (-(D:ℤ_[q])*T*y)) := by
  apply GA.ext
  intro q
  simp only [ly,evG_irat,qrat_lower,evG_ig,kin_lower]
  push_cast
  rfl

theorem replace_term (q : Primes) (m n : ℕ)
    (hN : N = D*T*q.val^m*q.val) (he : N.factorization q.val = n+2)
    (hf : Music.Flagged N f) (i : Fin q.val) :
    ∃ j : ℕ, hereK q (Hecke.lower q (n+1) i) • f =
      ly D T (↑(j*q.val^m : ℕ)) • f := by
  obtain ⟨u,hu⟩ := Music.unit_N N q
  rw [he,hN,Nat.cast_mul,pow_succ _ (n+1),← mul_assoc] at hu
  have hp : (q.val:ℤ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have hM := mul_right_cancel₀ hp hu
  have hn := (padic_isUnit q _).mp u.isUnit
  let z := -(i.val:ZMod q.val) / PadicInt.toZMod (u:ℤ_[q])
  let j := z.val
  have hj : (q.val:ℤ_[q]) ∣ (i.val:ℤ_[q])+u*j := by
    apply (toZMod_eq_zero q _).mp
    rw [map_add,map_mul,map_natCast,map_natCast,show (j:ZMod q.val) = z from
      ZMod.natCast_zmod_val z,mul_comm,div_mul_cancel₀ _ hn,add_neg_cancel]
  let k : KA := fun l : Primes => GL2.lower (-(D:ℤ_[l])*T*↑(j*q.val^m : ℕ))
  have hk : k⁻¹ * KA.single q (Hecke.lower q (n+1) i) ∈ (Level.gamma0 N).ka := by
    rw [Level.mem_ka]
    intro l
    by_cases hl : l = q
    · subst l
      rw [Level.gamma0_apply,he,mem_flag,residue_eq_zero_iff]
      simp only [Pi.mul_apply,Pi.inv_apply,k,KA.single_self,Hecke.lower,
        ← GL2.lower_neg, ← GL2.lower_add, GL2.lower_c]
      rw [show -(-(D:ℤ_[q])*T*↑(j*q.val^m : ℕ)) + i.val*q.val^(n+1) =
          ((i.val:ℤ_[q])+u*j)*q.val^(n+1) by
            rw [Nat.cast_mul]
            simp only [Nat.cast_mul] at hM
            linear_combination (j:ℤ_[q])*hM]
      rw [pow_succ _ (n+1),mul_comm]
      exact mul_dvd_mul_right hj _
    · rw [flag_dvd]
      simp only [Pi.mul_apply,Pi.inv_apply,k,KA.single_ne hl,mul_one,
        ← GL2.lower_neg, GL2.lower_c]
      rw [hN,Nat.cast_mul]
      apply (associated_mul_unit_right _ _ (padic_isUnit_prime hl)).dvd_iff_dvd_left.mp
      push_cast
      exact ⟨(j:ℤ_[l]),by ring⟩
  refine ⟨j,?_⟩
  rw [ly_ig,← ig_single]
  change _ = ig k • f
  apply inv_smul_eq_iff.mp
  rw [← mul_smul,← map_inv,← map_mul,hf.eq_ig hk]

/-- Vanishing of the actual minimal-level trace rules out a vector on which
all multiples of the last displacement give the same projected result. -/
theorem last_trace (q : Primes) (m : ℕ)
    (hN : N = D*T*q.val^m*q.val) (he : 2 ≤ N.factorization q.val)
    (hf : Music.Lead A N f) (P : Music →ₗ[ℂ] Music) (hne : P f ≠ 0)
    (hfix : ∀ j : ℕ, P (ly D T (↑(j*q.val^m : ℕ)) • f) = P f) : False := by
  obtain ⟨n,hn⟩ : ∃ n, N.factorization q.val = n+2 :=
    ⟨N.factorization q.val-2, by omega⟩
  have h := congrArg P (hf.lower (q:=q) hn)
  rw [Lower_succ_succ, map_sum,map_zero] at h
  have hh (i : Fin q.val) : P (hereK q (Hecke.lower q (n+1) i) • f) = P f := by
    obtain ⟨j,hj⟩ := replace_term q m n hN hn hf.level i
    rw [hj,hfix]
  simp_rw [hh] at h
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ] at h
  exact (smul_ne_zero (by exact_mod_cast q.property.ne_zero : (q.val:ℂ) ≠ 0) hne) h

end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamOrder.lean -/
section
namespace OldestOpen.Khawwam.Orbit
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A lower translation of period p^(m+1), with vanishing last trace,
has primitive eigenvalue on every nonzero eigenvector satisfying that trace. -/
theorem order_from_trace {p m : ℕ} (hp : p.Prime)
    {T : V →ₗ[ℂ] V} {v : V} {z : ℂ} (hv : v ≠ 0)
    (he : T v = z • v) (hper : (T^(p^(m+1))) v = v)
    (htr : ∑ i : Fin p, (T^(i.val*p^m)) v = 0) :
    IsPrimitiveRoot z (p^(m+1)) := by
  have hpw (n : ℕ) : (T^n) v = (z^n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, he, smul_smul, pow_succ]
  rw [hpw] at hper
  have h1 : z^(p^(m+1)) = 1 :=
    (smul_left_injective ℂ hv) (hper.trans (one_smul ℂ v).symm)
  have h2 : z^(p^m) ≠ 1 := by
    intro h
    have hx (i : Fin p) : (T^(i.val*p^m)) v = v := by
      rw [hpw, Nat.mul_comm, pow_mul, h, one_pow, one_smul]
    simp_rw [hx] at htr
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ] at htr
    exact (smul_ne_zero (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0) hv) htr
  obtain ⟨k,hk,hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  have hkm : k = m+1 := by
    by_contra h
    apply h2
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hord]
    exact pow_dvd_pow p (by omega)
  rw [hkm] at hord
  rw [← hord]
  exact IsPrimitiveRoot.orderOf z

#print axioms order_from_trace
end OldestOpen.Khawwam.Orbit
end

/- Source file KhawwamHigh.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.Transcendence.MixedTate
open Auto Classic Elliptic Modular UpperHalfPlane ModularForm
open Nat (Primes)
variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

def Commutes (D T : ℕ) (f : Music) : Prop :=
  ∀ y x : ℤ, ly D T y • ux D x • f = xy D T x y • f

theorem cubic (hN : N = D^2*T) (ht : D ∣ T) (hf : Music.Flagged N f) :
    Commutes D T f := by
  have hd : (D:ℤ) ∣ T := by exact_mod_cast ht
  intro y x
  apply exchange hN hf
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
  · rw [mul_sub,mul_one,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _)

def proj (D : ℕ) [NeZero D] := project (psi D) (fun z => act (ux D z.val)) 1

theorem proj_eq (D T : ℕ) [NeZero D] (f : Music) : proj D f = line D T f := by
  simp [proj, project_apply, line, part, tile,xy,act]

theorem proj_swap (hc : Commutes D T f) (y : ℤ) :
    proj D (ly D T y • f) = ly D T y • proj D f := by
  unfold proj
  rw [project_apply,project_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_comm (ly _ _ _)]
  change _ • (ux D _ • ly D T y • f) = _ • (ly D T y • ux D _ • f)
  rw [hc,xy,mul_smul]

theorem line_eigen [Sys.Euler] (hN : N = D^2*T) (ha : A.Pervasive)
    (hf : Music.Lead A N f) (hn : f ≠ 0) (hc : Commutes D T f) (hd : 1 < D) :
    ∃ z : ℂ, ly D T 1 • line D T f = z • line D T f := by
  have hh : ∀ y x : ZMod D, act (ly D T y.val) (tile D T f x 0) = tile D T f x y := by
    intro y x
    simp only [act,LinearMap.coe_mk,AddHom.coe_mk,tile,ZMod.val_zero,Nat.cast_zero]
    rw [xy,ly_zero,mul_one,hc]
  obtain ⟨z,hz⟩ := eigen psi_prim (tile_upper hN hf.level) _ hh
    (diagonal_line hN ha hf hn _ 1)
  refine ⟨z,?_⟩
  have hv : (1:ZMod D).val = 1 := by
    simpa using (show (↑(1:ℕ) : ZMod D).val = 1 by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hd])
  rw [hv, Nat.cast_one] at hz
  exact hz

theorem eigen_nat {v : Music} {z : ℂ} (he : ly D T 1 • v = z • v) (n : ℕ) :
    ly D T n • v = z^n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,ly_add,mul_smul,he,smul_comm (ly ..),ih,smul_smul,pow_succ']

theorem exact_order (q : Primes) (m : ℕ) (hd : D = q.val^(m+1)) (hN : N = D^2*T)
    (hf : Music.Lead A N f) (hc : Commutes D T f) (hv : line D T f ≠ 0)
    {z : ℂ} (he : ly D T 1 • line D T f = z • line D T f) :
    IsPrimitiveRoot z D := by
  have hfix : ly D T D • f = f := by
    simpa [xy] using congr_xy hN hf.level 0 0 D 0 rfl (by simp)
  have hp (n : ℕ) : proj D (ly D T n • f) = z^n • line D T f := by
    rw [proj_swap hc,proj_eq D T,eigen_nat he]
  have hz : z^D = 1 := by
    apply smul_left_injective ℂ hv
    change z^D • line D T f = (1:ℂ) • line D T f
    rw [← hp,hfix,proj_eq D T,one_smul]
  have hl : z^(q.val^m) ≠ 1 := by
    intro h
    have ht : N = D*T*q.val^m*q.val := by rw [hN,hd,pow_succ]; ring
    have hdv : q.val^2 ∣ N := by
      rw [hN,hd]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_pow_self _ (by omega)) 2) _
    refine last_trace q m ht ((q.property.pow_dvd_iff_le_factorization (NeZero.ne N)).mp hdv)
      hf (proj D) (by rwa [proj_eq D T]) fun j => ?_
    rw [hp,Nat.mul_comm j,pow_mul,h,one_pow,one_smul,proj_eq D T]
  have hdiv := orderOf_dvd_of_pow_eq_one hz
  rw [hd] at hdiv
  obtain ⟨k,hk,ho⟩ := (Nat.dvd_prime_pow q.property).mp hdiv
  have hkm : k = m+1 := by
    by_contra h
    apply hl
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ho]
    exact pow_dvd_pow _ (by omega)
  rw [hkm,← hd] at ho
  rw [← ho]
  exact IsPrimitiveRoot.orderOf z

theorem restriction [Sys.Euler] [QGalois] (q : Primes) (m : ℕ)
    (hd : D = q.val^(m+1)) (hN : N = D^2*T) (ha : A.Pervasive)
    (hf : Music.Lead A N f) (hn : f ≠ 0) (hc : Commutes D T f)
    (r : ℕ) (hr : r.Coprime D) : r*r ≡ 1 [MOD D] := by
  have hgt : 1 < D := hd.symm ▸ one_lt_pow₀ q.property.one_lt (Nat.succ_ne_zero m)
  obtain ⟨z,he⟩ := line_eigen hN ha hf hn hc hgt
  have hnz := line_nonzero ha hf hn hN
  have hv : line D T f ≠ 0 := by intro h; simp [h] at hnz
  have hz := exact_order q m hd hN hf hc hv he
  let v := line D T f
  let a := (Music.note 1 f)⁻¹
  have h₁ := hf.first hn ha
  have ha' : a ≠ 0 := inv_ne_zero h₁
  let g : Weight.Forms 0 N := ((a • v) 1).cuspForm ((line_at hN hf.level).smul a)
    (((line_cusp hf.cusp).smul a) 1)
  have hg : (g : ℍ → ℂ) = a • (v 1).val := by
    change Tone.val ((a • v) 1) = _
    rw [Sect.smul_apply,map_smul]
  have hg0 : (g : ℍ → ℂ) ≠ 0 := by rw [hg]; exact smul_ne_zero ha' hnz
  have hrat (n : ℕ) : ∃ b : ℚ, coeff g n = (b:ℂ) := by
    change ∃ b : ℚ, (qExpansion 1 ((a • v) 1).val).coeff n = (b:ℂ)
    rw [Sect.smul_apply,← Tone.notes_eq ((line_at hN hf.level).smul a)]
    change ∃ b : ℚ, Music.note n (a • line D T f) = (b:ℂ)
    rw [map_smul,smul_eq_mul,line_note hf.level,hf.melody hn ha n]
    split
    · refine ⟨D*(A.coeff n:ℚ),?_⟩
      push_cast
      unfold a
      field_simp
    · exact ⟨0,by simp⟩
  have heg : (g : ℍ → ℂ) ∣[Weight.wt 0] (shear ((D:ℤ)*T)) = z • (g : ℍ → ℂ) := by
    rw [hg, SL_smul_slash, ← ly_eval]
    change a • ((ly D T 1 • line D T f) 1).val = _
    rw [he,Sect.smul_apply,map_smul,smul_comm]
  have hdv : D ∣ N := by rw [hN,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  exact square_units hg0 hrat heg (NeZero.pos _) hdv hz r hr

#print axioms restriction
end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamConductor.lean -/
section

/-! A direct bound on the minimal level for a pervasive Atlas.
The proof uses the Fourier expansion and newness of Music.Lead. -/
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Classic
open Nat (Primes)
variable [Sys.Euler] {N : ℕ} [NeZero N] {f : Music} {A : Atlas}

theorem cubic_restriction (ha : A.Pervasive) (hf : Music.Lead A N f) (hn : f ≠ 0)
    (q : Primes) (m : ℕ) (hh : 3*(m+1) ≤ N.factorization q.val)
    (r : ℕ) (hr : r.Coprime (q.val^(m+1))) :
    r*r ≡ 1 [MOD q.val^(m+1)] := by
  letI : Weighted := Weighted.assemblyStep
  letI : QGalois := MCurve.assemblyStepQGalois
  letI : NeZero (q.val^(m+1)) := ⟨pow_ne_zero _ q.property.ne_zero⟩
  have hd := (q.property.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr hh
  rw [mul_comm, pow_mul,pow_succ _ 2] at hd
  obtain ⟨s,hs⟩ := hd
  rw [mul_assoc] at hs
  exact restriction q m rfl hs ha hf hn (cubic hs (dvd_mul_right ..) hf.level) r hr

def orbitCap (p : ℕ) : ℕ := if p = 2 then 11 else if p = 3 then 5 else 2

theorem conductor_cap (ha : A.Pervasive) (hf : Music.Lead A N f) (hn : f ≠ 0)
    (p : ℕ) (hp : p.Prime) : N.factorization p ≤ orbitCap p := by
  by_contra! h
  by_cases h2 : p = 2
  · subst p
    change 11 < N.factorization 2 at h
    exact (by decide : ¬ (3*3 ≡ 1 [MOD 2^4]))
      (cubic_restriction ha hf hn ⟨2,hp⟩ 3 h 3 (by change Nat.Coprime 3 (2^4); decide))
  by_cases h3 : p = 3
  · subst p
    change 5 < N.factorization 3 at h
    exact (by decide : ¬ (2*2 ≡ 1 [MOD 3^2]))
      (cubic_restriction ha hf hn ⟨3,hp⟩ 1 h 2 (by change Nat.Coprime 2 (3^2); decide))
  simp only [orbitCap,h2,h3,ite_false] at h
  have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have h5 : 5 ≤ p := by have := hp.two_le; omega
  have hu : Nat.Coprime 2 p := (Nat.coprime_primes (by decide) hp).mpr (Ne.symm h2)
  have ht := cubic_restriction ha hf hn ⟨p,hp⟩ 0 h 2 (by change Nat.Coprime 2 (p^1); rwa [pow_one])
  change (4 : ℕ) % p^1 = 1 % p^1 at ht
  rw [pow_one, Nat.mod_eq_of_lt (by omega : 4 < p),Nat.mod_eq_of_lt hp.one_lt] at ht
  contradiction

#print axioms cubic_restriction
#print axioms conductor_cap
end OldestOpen.Khawwam.Orbit
end

/- Source file KhawwamSectors.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic
variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

def freq (a : ZMod D) := project (psi D) (fun z => act (ux D z.val)) a

theorem freq_apply (a : ZMod D) (g : Music) :
    freq a g = ∑ x : ZMod D, psi D (x*(-a)) • (ux D x.val • g) := project_apply .. 

theorem freq_ly (a y : ZMod D) : freq a (ly D T y.val • f) = part (psi D) (tile D T f) a y := by
  simp only [freq_apply,part,tile,xy,mul_smul]

theorem freq_zero (a : ZMod D) : freq a f = part (psi D) (tile D T f) a 0 := by
  simpa using (freq_ly (f:=f) (T:=T) a 0)

theorem all_freq (g h : Music) (he : ∀ a : ZMod D, freq a g = freq a h) : g = h := by
  have hh (v : Music) : ∑ a : ZMod D, freq a v = (D:ℂ) • v := by
    simp_rw [freq_apply]
    rw [Finset.sum_comm]
    simp_rw [show ∀ x a : ZMod D, x * -a = a * -x by intros; ring,
      ← Finset.sum_smul, AddChar.sum_mulShift _ psi_prim]
    simp
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have e : (D:ℂ) • g = (D:ℂ) • h := by rw [← hh, ← hh]; simp_rw [he]
  simpa [inv_smul_smul₀ hd] using congrArg (fun v : Music => (D:ℂ)⁻¹ • v) e

theorem freq_ux (hN : N = D^2*T) (hf : Music.Flagged N f) (x a : ZMod D) :
    freq a (ux D x.val • f) = psi D (x*a) • freq a f := by
  rw [freq_apply, freq_apply, Finset.smul_sum]
  refine Fintype.sum_bijective _ (AddGroup.addRight_bijective x) _ _ fun z => ?_
  have he := tile_upper hN hf z x 0
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,tile,ZMod.val_zero,Nat.cast_zero,xy,ly_zero,mul_one] at he
  rw [he,smul_smul,← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem freq_scalar [Sys.Euler] (hN : N = D^2*T) (ha : A.Pervasive)
    (hf : Music.Lead A N f) (hn : f ≠ 0) :
    ∃ c : ZMod D → ℂ, ∀ a s : ZMod D, freq a (ly D T (a*s).val • f) = c s • freq a f := by
  choose v hv using diagonal_line hN ha hf hn (psi D)
  refine ⟨fun s => (D:ℂ)⁻¹*v s,fun a s => ?_⟩
  have e := sector psi_prim (tile_upper hN hf.level) s a _ (hv s)
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [freq_ly,freq_zero (T:=T) (f:=f) a,mul_smul,← e,inv_smul_smul₀ hd]

theorem ly_period (hN : N = D^2*T) (hf : Music.Flagged N f) (y Y : ℤ)
    (h : (y : ZMod D) = Y) : ly D T y • f = ly D T Y • f := by
  simpa [xy] using congr_xy hN hf 0 0 y Y rfl h

theorem lx_period (hN : N = D^2*T) (hf : Music.Flagged N f) (x X : ℤ)
    (h : (x : ZMod D) = X) : ux D x • f = ux D X • f := by
  simpa [xy] using congr_xy hN hf x X 0 0 h rfl

theorem half_lower (hN : N = 16^2*T) (hf : Music.Lead A N f) :
    ly 16 T 8 • f = -f := by
  let q : Nat.Primes := ⟨2,by decide⟩
  have ht : N = 16*T*q.val^3*q.val := by change N = 16*T*2^3*2; rw [hN]; ring
  have hd : 2 ≤ N.factorization q.val := by
    apply (q.prop.pow_dvd_iff_le_factorization (NeZero.ne N)).mp
    exact hN ▸ dvd_mul_of_dvd_left (by change 2^2 ∣ (16:ℕ)^2; decide) _
  let P : Music →ₗ[ℂ] Music := LinearMap.id + act (ly 16 T 8)
  have hz : P f = 0 := by
    by_contra hn
    apply last_trace q 3 ht hd hf P hn
    intro j
    change ly 16 T (↑(j*2^3 : ℕ)) • f + ly 16 T 8 • ly 16 T (↑(j*2^3 : ℕ)) • f =
      f + ly 16 T 8 • f
    rw [← mul_smul,← ly_add]
    rcases Nat.even_or_odd j with ⟨a,ha⟩|⟨a,ha⟩
    · rw [ly_period hN hf.level (↑(j*2^3 : ℕ)) 0 (by
            rw [ha]; push_cast; ring_nf <;> simp [show (16:ZMod 16) = 0 by decide]),
          ly_period hN hf.level (8+↑(j*2^3 : ℕ)) 8 (by
            rw [ha]; push_cast; ring_nf <;> simp [show (16:ZMod 16) = 0 by decide]),ly_zero,one_smul]
    · rw [ly_period hN hf.level (↑(j*2^3 : ℕ)) 8 (by
            rw [ha]; push_cast; ring_nf <;> simp [show (16:ZMod 16) = 0 by decide]),
          ly_period hN hf.level (8+↑(j*2^3 : ℕ)) 0 (by
            rw [ha]; push_cast; ring_nf <;> simp [show (16:ZMod 16) = 0 by decide]),ly_zero,one_smul,add_comm]
  change f + ly 16 T 8 • f = 0 at hz
  exact eq_neg_of_add_eq_zero_left (add_comm .. |>.trans hz)

theorem half_upper (hN : N = 16^2*T) (hf : Music.Lead A N f) :
    ux 16 8 • f = -f := by
  have hm := half_lower hN (hf.move _ hf.level.mirror)
  have hq : ly 16 T 8 * irat (Music.mirror N) = irat (Music.mirror N) * ux 16 (-8) := by
    simp only [ly,ux,← map_mul]
    congr 1
    ext <;> simp [Music.mirror,hN] <;> ring
  rw [← mul_smul,hq,mul_smul,← smul_neg] at hm
  rw [lx_period hN hf.level 8 (-8) (by decide)]
  exact MulAction.injective _ hm

end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamOctave.lean -/
section
noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic
variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

theorem psi_pow (x : ZMod D) (n : ℕ) : psi D (x*n) = psi D x ^ n := by
  rw [mul_comm,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]

theorem prim_psi (D : ℕ) [NeZero D] : IsPrimitiveRoot (psi D 1) D := by
  have h := Complex.isPrimitiveRoot_exp D (NeZero.ne _)
  have hh := AddChar.zmodChar_apply' h.pow_eq_one 1
  simp only [Nat.cast_one,pow_one] at hh
  unfold psi
  rwa [hh]

theorem even_freq (hN : N = D^2*T) (hf : Music.Flagged N f) (x a : ZMod D)
    (hh : ux D x.val • f = -f) (ha : x*a = 0) : freq a f = 0 := by
  have e := freq_ux hN hf x a
  rw [hh,map_neg,ha,AddChar.map_zero_eq_one,one_smul] at e
  have he : (2:ℂ) • freq a f = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem oct (hN : N = 16^2*T) (ht : 2 ∣ T)
    [Sys.Euler] (ha : A.Pervasive) (hf : Music.Lead A N f) (hn : f ≠ 0) :
    ∃ b : ℕ, b < 8 ∧ b % 2 = 1 ∧ ly 16 T 2 • f = ux 16 (2*b) • f := by
  have h8 : N = 8^2*(4*T) := by rw [hN]; ring
  have hd : 8 ∣ 4*T := by omega
  have hc := cubic h8 hd hf.level
  obtain ⟨z,he⟩ := line_eigen h8 ha hf hn hc (by decide)
  have hv : line 8 (4*T) f ≠ 0 := by
    intro h
    have hz := line_nonzero ha hf hn h8
    simp [h] at hz
  have hz := exact_order ⟨2,by decide⟩ 2 rfl h8 hf hc hv he
  obtain ⟨b,hb,hz'⟩ := (prim_psi 8).eq_pow_of_pow_eq_one hz.pow_eq_one
  have hb' : b % 2 = 1 := by
    have heq := ((prim_psi 8).pow_iff_coprime (by decide) b).mp (hz'.symm ▸ hz)
    interval_cases b <;> first | decide | contradiction
  obtain ⟨c,hc'⟩ := freq_scalar h8 ha hf hn
  have hc1 (s : ZMod 8) : c s = psi 8 (b*s) := by
    have hs := hc' 1 s
    rw [one_mul] at hs
    change proj 8 _ = c s • proj 8 f at hs
    rw [proj_swap hc,proj_eq 8 (4*T),eigen_nat he,← hz',← pow_mul,
        ← psi_pow, one_mul,Nat.cast_mul,ZMod.natCast_zmod_val] at hs
    exact (smul_left_injective ℂ hv) hs.symm
  have ht4 : ux 8 (↑(4:ZMod 8).val) • f = -f := by
    have h : ux 8 (↑(4:ZMod 8).val) = ux 16 8 := by
      rw [show (4:ZMod 8).val = 4 by decide]
      norm_num [ux]
    rw [h,half_upper hN hf]
  have he8 : ly 8 (4*T) 1 • f = ux 8 (↑(b:ZMod 8).val) • f := by
    apply all_freq (D:=8)
    intro a
    rw [freq_ux h8 hf.level]
    rcases (show ∀ a : ZMod 8, a*a=1 ∨ 4*a=0 by decide) a with h|h
    · have h' := hc' a a
      rw [h,show (1:ZMod 8).val = 1 by decide,Nat.cast_one,hc1] at h'
      exact h'
    · have hu := even_freq h8 hf.level 4 a ht4 h
      rw [hu,smul_zero]
      have hswap : freq a (ly 8 (4*T) 1 • f) = ly 8 (4*T) 1 • freq a f := by
        rw [freq_apply,freq_apply,Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_comm (ly _ _ _),hc,xy,mul_smul]
      rw [hswap,hu,smul_zero]
  refine ⟨b,hb,hb',?_⟩
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hb] at he8
  have hl : ly 16 T 2 = ly 8 (4*T) 1 := by unfold ly; congr 2; push_cast; ring
  have hu : ux 16 (2*b) = ux 8 b := by unfold ux; congr 2; push_cast; ring
  rw [hl,hu,he8]

end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamSixteen.lean -/
section
noncomputable section
namespace OldestOpen.Khawwam.Orbit.Two
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic

abbrev R := ZMod 16
abbrev w := psi 16
def odd (b : R) : Prop := 8*b=8
def even (b : R) : Prop := 8*b=0
instance (b : R) : Decidable (odd b) := inferInstanceAs (Decidable (8*b=8))
instance (b : R) : Decidable (even b) := inferInstanceAs (Decidable (8*b=0))
def delta (t b : R) := 2-2*b*t
def X (t s : R) := s*(1-t*s+(t*s)^2-(t*s)^3)
def Y (t s : R) := 1+t*s
def phase (t b s : R) := X t s+(b+t)*Y t s

set_option maxHeartbeats 8000000

theorem step_check : ∀ t b : R, even t → odd b → ∀ u : R, odd u →
    let y := u-2*b*t
    let v := (b+t)*delta t b
    v+t*(2*b)*v*y-2*b = 0 ∧ u*(1-t*v*y)-y = 0 ∧ y+2=u+delta t b := by decide

theorem reach_check : ∀ d : R, 4*d=8 → ∀ y : R, odd y →
    ∃ n : Fin 8, y = 1+(n.val:R)*d := by decide

theorem pair_check : ∀ b a : R, odd b → odd a →
    ((2+b*a^3 = (b+2)*a ∧ -2+b*a^3 = (b-2)*a) ∨
     (2+b*a^3 = (b-2)*a ∧ -2+b*a^3 = (b+2)*a)) := by decide

theorem phase_check : ∀ t b : R, even t → odd b →
    let B := b+t
    (phase t b (B+2) = 2*b+2 ∧ phase t b (B-2) = 2*b+(-2)) ∨
    (phase t b (B+2) = 2*b+(-2) ∧ phase t b (B-2) = 2*b+2) := by decide

theorem factor_check : ∀ t s : R, even t →
    X t s+t*s*X t s*1-s = 0 ∧ Y t s*(1-t*X t s*1)-1 = 0 ∧ odd (Y t s) := by decide

theorem misc_check : ∀ t b : R, even t → odd b → odd (b+t) ∧ 4*delta t b = 8 := by decide

variable {N T : ℕ} [NeZero N] {f : Music} {A : Atlas}

def U (x : R) := ux 16 x.val
def L (T : ℕ) (y : R) := ly 16 T y.val

theorem Ladd (hN : N = 16^2*T) (hf : Music.Flagged N f) (y z : R) :
    L T y • L T z • f = L T (y+z) • f := by
  unfold L
  rw [← mul_smul,← ly_add]
  exact ly_period hN hf _ _ (by simp)

theorem action (hN : N = 16^2*T) (hf : Music.Flagged N f) (x X y Y : R)
    (hx : X+T*x*X*y-x = 0) (hy : Y*(1-T*X*y)-y = 0) :
    L T y • U x • f = U X • L T Y • f := by
  unfold U L
  rw [← mul_smul (ux ..)]
  apply exchange hN hf
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa using hx
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa using hy

theorem freqU (hN : N = 16^2*T) (hf : Music.Flagged N f) (x y a : R) :
    freq a (U x • L T y • f) = w (x*a) • freq a (L T y • f) := by
  rw [freq_apply,freq_apply,Finset.smul_sum]
  refine Fintype.sum_bijective _ (AddGroup.addRight_bijective x) _ _ fun z => ?_
  have he := tile_upper hN hf z x y
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,tile,xy,mul_smul] at he
  unfold U L
  rw [he,smul_smul (w (x*a)),← AddChar.map_add_eq_mul]
  congr 2
  ring

def coeffs (T : ℕ) (f : Music) (c : R → ℂ) : Prop :=
  ∀ a s : R, freq a (L T (a*s) • f) = c s • freq a f

theorem proj1 {c : R → ℂ} (hc : coeffs T f c) (y : R) :
    freq (1:R) (L T y • f) = c y • freq (1:R) f := by simpa using hc 1 y

theorem projX {c : R → ℂ} (hN : N = 16^2*T) (hf : Music.Flagged N f)
    (hc : coeffs T f c) (x y : R) :
    freq (1:R) (U x • L T y • f) = (w x * c y) • freq (1:R) f := by
  rw [freqU hN hf,proj1 hc,mul_one,smul_smul]

theorem odd_phase {c : R → ℂ} (hN : N = 16^2*T) (hf : Music.Flagged N f)
    (hn : freq (1:R) f ≠ 0) (hc : coeffs T f c)
    (ht : even T) (b : R) (hb : odd b) (h2 : L T 2 • f = U (2*b) • f) :
    ∃ K : ℂ, ∀ y : R, odd y → c y = K*w ((b+T)*y) := by
  let d := delta T b
  let B := b+(T:R)
  have hd : 4*d=8 := (misc_check _ _ ht hb).2
  have step (u : R) (hu : odd u) : c (u+d) = w (B*d)*c u := by
    let y := u-2*b*T
    obtain ⟨hx,hy,he⟩ := step_check _ _ ht hb u hu
    have hh : L T (u+d) • f = U (B*d) • L T u • f := by
      rw [← show y+2=u+d from he,← Ladd hN hf,h2, action hN hf _ _ _ _ hx hy]
    apply smul_left_injective ℂ hn
    change c _ • freq (1:R) f = _ • freq (1:R) f
    rw [← proj1 hc,hh,projX hN hf hc]
  let K := c 1 * w (-B)
  have powstep (n : ℕ) : c (1+n*d) = K*w (B*(1+n*d)) := by
    induction n with
    | zero =>
      simp only [K,Nat.cast_zero,zero_mul,add_zero,mul_one,mul_assoc,
        ← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
    | succ n ih =>
      have hu : odd (1+(n:R)*d) := by
        unfold odd
        rw [mul_add,mul_one,mul_left_comm (8:R),show 8*d=0 from
          (show ∀ x : R, 4*x=8 → 8*x=0 by decide) d hd,mul_zero,add_zero]
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,step _ hu,ih,mul_left_comm,
        ← AddChar.map_add_eq_mul,← mul_add,add_comm d]
  refine ⟨K, fun y hy => ?_⟩
  obtain ⟨n, rfl⟩ := reach_check d hd y hy
  exact powstep n.val

end OldestOpen.Khawwam.Orbit.Two

end
end

/- Source file KhawwamPhase.lean -/
section

noncomputable section
namespace OldestOpen.Khawwam.Orbit.Two
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic
variable {N T : ℕ} [NeZero N] {f : Music} {A : Atlas}

def S := w 2 + w (-2)

theorem wne (a : R) : w a ≠ 0 := by
  have h := w.map_add_eq_mul a (-a)
  rw [add_neg_cancel,AddChar.map_zero_eq_one] at h
  exact left_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)

theorem w8 : w 8 = -1 := by
  have hn : w 8 ≠ 1 := by
    intro h
    exact (by decide : (8:R) ≠ 0) ((psi_prim.zmod_char_eq_one_iff 16 _).mp h)
  have h : w 8*w 8 = 1 := by rw [← AddChar.map_add_eq_mul,show (8:R)+8=0 by decide,
    AddChar.map_zero_eq_one]
  exact (sq_eq_one_iff.mp (by rw [sq,h] : w 8 ^ 2 = 1)).resolve_left hn

theorem Sne : S ≠ 0 := by
  intro h
  have he : w 2 = -w (-2) := eq_neg_of_add_eq_zero_left h
  have h4 : w 4 = -1 := by
    have heq := congrArg (fun a : ℂ => a*w 2) he
    rw [neg_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,neg_add_cancel,
      AddChar.map_zero_eq_one,show (2:R)+2=4 by decide] at heq
    exact heq
  have h8 : w 8 = 1 := by
    rw [show (8:R)=4+4 by decide,AddChar.map_add_eq_mul,h4]; norm_num
  exact (by norm_num : (-1:ℂ) ≠ 1) (w8.symm.trans h8)

theorem even_zero (hN : N = 16^2*T) (hf : Music.Lead A N f) (ht : even T)
    (a : R) (ha : even a) : freq a (L T 1 • f) = 0 := by
  have h : U 8 • L T 1 • f = -(L T 1 • f) := by
    have he := (show ∀ t : R, even t →
      8+t*8*8*1-8 = 0 ∧ 1*(1-t*8*1)-1=0 by decide) _ ht
    rw [← action hN hf.level 8 8 1 1 he.1 he.2,
      show U 8 • f = -f by simpa [U,show (8:R).val=8 by decide] using half_upper hN hf,smul_neg]
  have e := freqU hN hf.level 8 1 a
  rw [h,map_neg,show 8*a=0 from ha,AddChar.map_zero_eq_one,one_smul] at e
  have he : (2:ℂ) • freq a (L T 1 • f) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem expand {c : R → ℂ} {K : ℂ} {B : R} (hN : N = 16^2*T)
    (hf : Music.Lead A N f) (ht : even T) (hB : odd B)
    (hc : coeffs T f c) (hK : ∀ y : R, odd y → c y = K*w (B*y)) :
    S • (L T 1 • f) = K • (U (B+2) • f + U (B-2) • f) := by
  apply all_freq (D:=16)
  intro a
  rw [map_smul _ S,map_smul _ K,map_add,show freq a (U (B+2) • f) = _ from freq_ux hN hf.level (B+2) a,
    show freq a (U (B-2) • f) = _ from freq_ux hN hf.level (B-2) a]
  rcases (show ∀ a : R, even a ∨ odd a by decide) a with ha|ha
  · have h8 : ux 16 (↑(8:R).val) • f = -f := by
      rw [show (8:R).val=8 by decide, Nat.cast_ofNat,half_upper hN hf]
    rw [even_zero hN hf ht a ha,even_freq hN hf.level 8 a h8 ha]
    simp
  obtain ⟨he,ho⟩ := (show ∀ a : R, odd a → a*a^3=1 ∧ odd (a^3) by decide) _ ha
  have e := hc a (a^3)
  rw [he,hK _ ho] at e
  rw [e,smul_smul S,← add_smul,smul_smul K]
  congr 1
  unfold S
  rw [mul_left_comm,add_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  rcases pair_check B a hB ha with ⟨h,j⟩|⟨h,j⟩
  · rw [h,j]
  · rw [h,j,add_comm (w _)]

theorem sign {c : R → ℂ} {K : ℂ} (hN : N = 16^2*T) (hf : Music.Lead A N f)
    (hn : freq (1:R) f ≠ 0) (ht : even T) (b : R) (hb : odd b)
    (hc : coeffs T f c) (hK : ∀ y : R, odd y → c y = K*w ((b+T)*y))
    (h2 : L T 2 • f = U (2*b) • f) : K^2=1 := by
  let B := b+(T:R)
  have ht1 := expand hN hf ht (misc_check _ _ ht hb).1 hc hK
  have t1 (s : R) : freq (1:R) (L T 1 • U s • f) =
      (K*w (phase T b s)) • freq (1:R) f := by
    obtain ⟨hx,hy,ho⟩ := factor_check _ s ht
    rw [action hN hf.level _ _ _ _ hx hy, projX hN hf.level hc,hK _ ho,phase,
      AddChar.map_add_eq_mul,mul_left_comm (w _)]
  have t2 : freq (1:R) (L T 1 • L T 1 • f) = w (2*b) • freq (1:R) f := by
    rw [Ladd hN hf.level,one_add_one_eq_two,h2]
    simpa only [U,w,mul_one] using freq_ux hN hf.level (2*b) 1
  have e := congrArg (fun g : Music => freq (1:R) (L T 1 • g)) ht1
  rw [smul_comm (L T 1) S,smul_comm (L T 1) K,smul_add,map_smul _ S,t2,map_smul _ K,
    map_add,t1,t1,← add_smul,smul_smul,smul_smul] at e
  have es := (smul_left_injective ℂ hn) e
  have hsum : w (phase T b (B+2)) + w (phase T b (B-2)) = w (2*b)*S := by
    unfold S B
    rw [mul_add,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    rcases phase_check _ _ ht hb with ⟨h,j⟩|⟨h,j⟩
    · rw [h,j]
    · rw [h,j,add_comm]
  apply mul_right_cancel₀ (mul_ne_zero (wne (2*b)) Sne)
  rw [one_mul,← hsum]
  change S * w (2*b) = K * (K * w (phase T b (B+2)) + K * w (phase T b (B-2))) at es
  rw [← mul_add,← mul_assoc,hsum,mul_comm S] at es
  rw [hsum,sq]
  exact es.symm

end OldestOpen.Khawwam.Orbit.Two

end
end

/- Source file KhawwamCusp.lean -/
section
noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open Auto Classic CongruenceSubgroup ModularForm UpperHalfPlane
open scoped Real MatrixGroups

variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

theorem width_shift (hf : (f 1).At (Gamma1 N)) (x : ZMod D) (n : ℕ) :
    Music.note n (ux D x.val • f) = Music.note n f * psi D (x*n) := by
  let b := (x.val:ℚ)/D
  have hq : QG.upper (-(x.val:ℚ)/D) = (QG.upper b)⁻¹ := by
    apply QG.ext
    simp [b,neg_div,GL2.upper_neg]
  have hr : rational (QG.upper b) = Umat b := by
    apply Units.ext
    rw [rational_val, Umat, val_B (by norm_num : (0:ℚ) < 1*1)]
    rfl
  have he : ((ux D x.val • f) 1).val = (f 1).val ∣[(2:ℤ)] (Umat b) := by
    change (f (1 * ux D (↑x.val)) ).val = _
    simp only [ux,Int.cast_natCast,hq,one_mul]
    rw [← mul_one (irat _),Sect.equiv,Tone.val_inv_smul,hr]
  have hx : Complex.exp (2*π*Complex.I*b) = psi D x := by
    unfold psi
    rw [AddChar.zmodChar_apply,← Complex.exp_nat_mul]
    congr 1
    dsimp [b]
    push_cast
    ring
  have hs : Score ((ux D x.val • f) 1).val
      (fun i => Music.notes f i * Complex.exp (2*π*Complex.I*b)^i) := he.symm ▸ (Tone.score hf).shift b
  rw [Music.note_eq,Music.notes_apply,Tone.plays hs]
  change Music.note n f * _ = _
  rw [hx,mul_comm x,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]

namespace Two
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Weight.Descent

theorem freq_first (hf : (f 1).At (Gamma1 N)) :
    Music.note 1 (freq (1:R) f) = 16 * Music.note 1 f := by
  rw [freq_apply,map_sum]
  have h (x : R) :
      Music.note 1 (w (x * -1) • ux 16 x.val • f) = Music.note 1 f := by
    rw [map_smul,width_shift hf,smul_eq_mul,Nat.cast_one,mul_one,
      mul_comm (Music.note 1 f),← mul_assoc,← AddChar.map_add_eq_mul,mul_neg,mul_one,
      neg_add_cancel,AddChar.map_zero_eq_one,one_mul]
  change (∑ x : R, Music.note 1 (w (x * -1) • ux 16 x.val • f)) = _
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  norm_num

theorem at_lower (hN : N = 16^2*T) (hf : Music.Flagged N f) (y : ℤ) :
    ((ly 16 T y • f) 1).At (Gamma1 N) := by
  rw [Tone.at_iff]
  intro γ hγ
  have hg : sgK γ ∈ (Level.gamma0 N).ka :=
    Level.ka_mono (Level.gamma1_le_gamma0 N) ((sgK_mem_gamma1 N γ).mpr hγ)
  have hd : 16 ∣ N := by rw [hN,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hc := (Gamma1_mem ..).mp hγ
  have ha : (KA.res 16 (sgK γ)).a = 1 := by
    rw [res_sgK,sg_a, ← map_intCast (ZMod.castHom hd (ZMod 16)), hc.1, map_one]
  have hb : (KA.res 16 (sgK γ)).d = 1 := by
    rw [res_sgK,sg_d, ← map_intCast (ZMod.castHom hd (ZMod 16)), hc.2.1, map_one]
  have he := move hN hf (sgK γ) hg 0 0 y y (by simp) (by rw [ha,hb])
  simp only [xy,ux_zero,one_mul] at he
  rw [← Sect.equiv,irat_sgQ,mul_one,← one_mul (ig _),← Sect.shift_apply,he]

theorem first_lower {c : R → ℂ} (hN : N = 16^2*T) (hf : Music.Flagged N f)
    (hc : coeffs T f c) (j : ℕ) :
    Music.note 1 (ly 16 T j • f) = c j * Music.note 1 f := by
  have h := proj1 hc j
  unfold L at h
  rw [ly_period hN hf (↑(j:R).val) j (by rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val])] at h
  have e := congrArg (Music.note 1) h
  rw [freq_first (at_lower hN hf _),map_smul _ (c _),freq_first hf.sheet.tone,smul_eq_mul,
    mul_left_comm (c _)] at e
  exact mul_left_cancel₀ (by norm_num : (16:ℂ) ≠ 0) e

theorem conj_lower [Sys.Euler] [QGalois] {c : R → ℂ} (hN : N = 16^2*T)
    (ha : A.Pervasive) (hf : Music.Lead A N f) (hn : f ≠ 0) (hc : coeffs T f c)
    (σ : Gal(ℂ/ℚ)) (u : (ZMod N)ˣ) (hu : Cyclo σ u) :
    c (↑(↑u⁻¹ : ZMod N).val) = σ (c 1) := by
  let a := (Music.note 1 f)⁻¹
  have h1 := hf.first hn ha
  let g : Weight.Forms 0 N := ((a • f) 1).cuspForm (Music.Sheet.tone (hf.level.sheet.smul a))
    ((hf.cusp.smul a) 1)
  have ht : Twinned σ g g := by
    apply twinned_iff.mpr
    intro n
    have hh : coeff g n = (A.coeff n:ℂ) := by
      change (qExpansion 1 ((a • f) 1).val).coeff n = _
      rw [← Tone.notes_eq (Music.Sheet.tone (hf.level.sheet.smul a))]
      change Music.note n (a • f) = _
      rw [map_smul,smul_eq_mul,hf.melody hn ha n]
      unfold a
      field_simp
    rw [hh,map_intCast]
  let t := (16:ℤ)*T
  have hs (j : ℕ) : slashCoeff g (shear (t*j)) N = c j := by
    have hly : ly 16 T j = ly 16 (T*j) 1 := by
      unfold ly
      congr 2
      push_cast
      ring
    have he : (g : ℍ → ℂ) ∣[Weight.wt 0] (shear (t*j)) =
        a • ((ly 16 T j • f) 1).val := by
      have hg : (g : ℍ → ℂ) = a • (f 1).val := by
        change Tone.val ((a • f) 1) = _
        rw [Sect.smul_apply,map_smul]
      rw [hly,ly_eval,hg,SL_smul_slash,Int.natCast_mul,← mul_assoc]
      norm_num [t]
    have hw : HasQ 1 ((ly 16 T j • f) 1).val (Music.notes (ly 16 T j • f)) :=
      Tone.score (at_lower hN hf.level j)
    have hh := slashQ g (shear (t*j))
    rw [he] at hh
    have h := hh.unique ((hw.smul a).widen (NeZero.pos N)) (Nat.cast_pos.mpr (NeZero.pos N)) N
    rw [if_pos (dvd_refl N),Nat.div_self (NeZero.pos N)] at h
    rw [h,← Music.note_eq,first_lower hN hf.level hc]
    unfold a
    field_simp
  let j := (↑u⁻¹ : ZMod N).val
  have he : Twists u (shear (t*↑(1:ℕ))) (shear (t*j)) := by
    constructor <;> simp [shear,j]
  have hh := (slashQ g _).unique (ht.slash hu he) (Nat.cast_pos.mpr (NeZero.pos N)) N
  rw [hs,hs,Nat.cast_one] at hh
  exact hh

end Two
end OldestOpen.Khawwam.Orbit

end
end

/- Source file KhawwamDyadic.lean -/
section
noncomputable section
namespace OldestOpen.Khawwam.Orbit.Two
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.Transcendence.MixedTate
open Auto Classic Elliptic Modular.Weight.Descent
variable {N T : ℕ} [NeZero N] {f : Music} {A : Atlas}

theorem faithful {a b : R} (h : w a = w b) : a = b := by
  apply sub_eq_zero.mp
  apply (psi_prim.zmod_char_eq_one_iff 16 _).mp
  change w _ = _
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,h,← AddChar.map_add_eq_mul,add_neg_cancel,
    AddChar.map_zero_eq_one]

theorem negate_phase [Sys.Euler] {c : R → ℂ} {K : ℂ} (B : R) (hB : odd B)
    (hN : N = 16^2*T) (ha : A.Pervasive) (hf : Music.Lead A N f) (hn : f ≠ 0)
    (hc : coeffs T f c) (hK : ∀ y : R, odd y → c y = K*w (B*y)) (hs : K^2=1) : False := by
  letI : Weighted := Weighted.assemblyStep
  letI : QGalois := MCurve.assemblyStepQGalois
  have hd : 16 ∣ N := by rw [hN]; exact dvd_mul_of_dvd_left (by decide) _
  obtain ⟨σ,hauto⟩ := send_power (by decide : 0<16) (prim_psi 16) 3 (by decide)
  obtain ⟨u,hu⟩ := exists_cyclo σ N
  have hp (x : R) : w 1 ^ x.val = w x := by
    rw [← psi_pow,ZMod.natCast_zmod_val,one_mul]
  have hσ (x : R) : σ (w x) = w (x*3) := by
    rw [← hp x,map_pow,hauto,← pow_mul,mul_comm,pow_mul,hp]
    simpa using (psi_pow x 3).symm
  have hm : ((u:ZMod N).val : R) = 3 := by
    have h := hu _ (((prim_psi 16).pow_eq_one_iff_dvd N).mpr hd)
    rw [hσ,← psi_pow,one_mul,one_mul] at h
    exact faithful h.symm
  have hk : ((↑u⁻¹:ZMod N).val : R) = 11 := by
    have e : ((↑u⁻¹:ZMod N).val : R) * ((u:ZMod N).val:R) = 1 := by
      have e' : ((↑u⁻¹:ZMod N).val : ZMod N) * ((u:ZMod N).val:ZMod N) = 1 := by simp
      have h := congrArg (ZMod.castHom hd (ZMod 16)) e'
      rw [map_mul,map_natCast,map_natCast,map_one] at h
      exact h
    rw [hm] at e
    exact (show ∀ x : R, x*3=1 → x=11 by decide) _ e
  have hfix : σ K = K := by rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  have hk0 : K ≠ 0 := by intro h; simp [h] at hs
  have e := conj_lower hN ha hf hn hc σ u hu
  rw [hk,hK 11 (by decide),hK 1 (by decide),mul_one,map_mul σ,hfix,hσ] at e
  exact (show ∀ x : R, odd x → x*11 ≠ x*3 by decide) B hB (faithful (mul_left_cancel₀ hk0 e))

theorem dyadic [Sys.Euler] (ha : A.Pervasive) (hf : Music.Lead A N f) (hn : f ≠ 0) :
    N.factorization 2 ≤ 8 := by
  by_contra! h
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr h
  obtain ⟨s,hs⟩ := hd
  let T := 2*s
  have hN : N = 16^2*T := by rw [hs]; dsimp [T]; ring
  have ht : even T := by
    unfold even T
    rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,show (8:R)*2=0 by decide,zero_mul]
  obtain ⟨b,hb,hbo,h2⟩ := oct hN (dvd_mul_right ..) ha hf hn
  have hodd : odd (b:R) := by interval_cases b <;> first | decide | contradiction
  have h2' : L T 2 • f = U (2*b) • f := by
    unfold U L
    rw [show (2:R).val=2 by decide,Nat.cast_ofNat,h2]
    exact lx_period hN hf.level _ _ (by rw [Int.cast_natCast,ZMod.natCast_zmod_val]; push_cast; rfl)
  obtain ⟨c,hc⟩ := freq_scalar hN ha hf hn
  have hv : freq (1:R) f ≠ 0 := by
    rw [freq_zero (T:=T)]
    intro he
    have hl := line_nonzero ha hf hn hN
    change line 16 T f = 0 at he
    simp [he] at hl
  obtain ⟨K,hK⟩ := odd_phase hN hf.level hv hc ht _ hodd h2'
  exact negate_phase _ (misc_check _ _ ht hodd).1 hN ha hf hn hc hK
    (sign hN hf hv ht _ hodd hc hK h2')

#print axioms dyadic
end OldestOpen.Khawwam.Orbit.Two

end
end

/- Source file KhawwamMartin.lean -/
section

/-!
Kimball Martin, arXiv:2302.13127v4, Proposition 2.1 => Corollary 2.2 for d=1.
This part has no dependency on any OAI or elliptic-curve declarations.
Martin's trace conclusion is an explicit argument, never an axiom.
-/
namespace OldestOpen.Khawwam.Martin
open Polynomial

def cap (p : ℕ) : ℕ := if p = 2 then 8 else if p = 3 then 5 else 2

/-- ceil((e - v_p(3))/2) - 1 - v_p(2), in the range of Proposition 2.1. -/
def depth (p e : ℕ) : ℕ :=
  (e + 1 - (if p = 3 then 1 else 0)) / 2 - 1 - (if p = 2 then 1 else 0)

def threshold (p : ℕ) : ℕ := if p = 2 then 9 else 3

def TraceAt (m : ℕ) : Prop :=
  ∃ z : ℂ, IsPrimitiveRoot z m ∧ ∃ t : ℚ, z + z⁻¹ = (t : ℂ)

/-- The trace generates a quadratic equation over the rationals. -/
theorem trace_totient {m : ℕ} (hm : 0 < m) (ht : TraceAt m) :
    Nat.totient m ≤ 2 := by
  obtain ⟨z,hz,t,e⟩ := ht
  have hn : z ≠ 0 := by
    intro h
    simpa [h,hm.ne'] using hz.pow_eq_one
  let P : ℚ[X] := X^2 - C t * X + 1
  have hdeg : P.natDegree = 2 := by
    unfold P
    compute_degree!
  have hmon : P.Monic := by
    change P.coeff P.natDegree = 1
    rw [hdeg]
    simp [P,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_add,coeff_one]
  have hroot : aeval z P = 0 := by
    simp only [P,map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C]
    change z^2 - (t:ℂ)*z + 1 = 0
    rw [← e,add_mul,inv_mul_cancel₀ hn]
    ring
  have h := natDegree_le_natDegree (minpoly.min ℚ z hmon hroot)
  rwa [← cyclotomic_eq_minpoly_rat hz hm, natDegree_cyclotomic, hdeg] at h

theorem cap_lt_threshold_le (p e : ℕ) (h : cap p < e) : threshold p ≤ e := by
  simp only [cap,threshold] at *
  split_ifs at * <;> omega

theorem too_many {p e : ℕ} (hp : p.Prime) (h : cap p < e) :
    2 < Nat.totient (p ^ depth p e) := by
  have hr : 0 < depth p e := by
    simp only [depth,cap] at *
    split_ifs at * <;> omega
  rw [Nat.totient_prime_pow hp hr]
  by_cases h2 : p = 2
  · subst p
    have h4 : 2 ≤ depth 2 e - 1 := by
      norm_num [cap] at h
      norm_num [depth] <;> omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h4
    simpa only [show (2:ℕ)-1=1 by decide, mul_one] using
      (show 2 < 2^(depth 2 e - 1) from lt_of_lt_of_le (by decide : 2 < 2^2) hpow)
  by_cases h3 : p = 3
  · subst p
    have h3' : 1 ≤ depth 3 e - 1 := by
      norm_num [cap] at h
      norm_num [depth] <;> omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) h3'
    omega
  have h5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    have := hp.two_le
    omega
  have h1 : 1 ≤ p^(depth p e - 1) := Nat.succ_le_of_lt (pow_pos hp.pos _)
  exact lt_of_lt_of_le (by omega : 2 < p-1) (Nat.le_mul_of_pos_left _ h1)

/-- The specialized arithmetic conclusion of Corollary 2.2. -/
theorem corollary22 {p e : ℕ} (hp : p.Prime)
    (h21 : threshold p ≤ e → TraceAt (p^depth p e)) : e ≤ cap p := by
  by_contra! h
  have htr := h21 (cap_lt_threshold_le p e h)
  exact (not_le.mpr (too_many hp h))
    (trace_totient (pow_pos hp.pos _) htr)

/-- Degree-divisibility version, for a provider with only the final clause
of Proposition 2.1. This uses φ(p^r) ∣ 2d with d=1. -/
theorem corollary22_dvd {p e : ℕ} (hp : p.Prime)
    (h21 : threshold p ≤ e → Nat.totient (p^depth p e) ∣ 2) : e ≤ cap p := by
  by_contra! h
  exact (not_le.mpr (too_many hp h)) (Nat.le_of_dvd (by decide)
    (h21 (cap_lt_threshold_le p e h)))

#print axioms trace_totient
#print axioms corollary22
#print axioms corollary22_dvd
end OldestOpen.Khawwam.Martin
end

/- Source file KhawwamMartinCases.lean -/
section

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
end

/- Source file KhawwamProposition.lean -/
section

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

end
end

/- Source file KhawwamMordell.lean -/
section

/-! The precise normalization and quantifiers used in the Abel package. -/
noncomputable section
namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL
open Classic OldestOpen.Khawwam.Martin

def normalizedNotes (f : Music) (n : ℕ) :=
  Music.note n f / Music.note 1 f

/-- Martin Prop. 2.1, trace formulation, restricted to the rational
Mordell curves and the specific minimal-level systems we use.
The proof is supplied below. -/
def Prop21ForMordell : Prop :=
  ∀ (B : ℤ), B ≠ 0 → ∀ (A : Atlas), Matches (mordell B ℚ) A → A.Pervasive →
    ∀ (N : ℕ) [NeZero N] (f : Music), Music.Lead A N f → f ≠ 0 →
      ∀ p : ℕ, p.Prime → threshold p ≤ N.factorization p →
        ∃ z : ℂ, IsPrimitiveRoot z (p^depth p (N.factorization p)) ∧
          z + z⁻¹ ∈ coeffField (normalizedNotes f)

theorem prop21_for_mordell [Sys.Euler] : Prop21ForMordell := by
  intro B hn A hm ha N hN f hf hne p hp h
  exact OldestOpen.Khawwam.Orbit.proposition21 ha hf hne p hp h

#check prop21_for_mordell
#print axioms prop21_for_mordell
end OldestOpen.Khawwam.Abel

end
end
