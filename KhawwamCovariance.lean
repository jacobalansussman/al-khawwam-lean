import KhawwamMoves
import KhawwamOrbit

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
