import KhawwamPitch
import KhawwamCommute
import KhawwamLastTrace
import KhawwamOrder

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
