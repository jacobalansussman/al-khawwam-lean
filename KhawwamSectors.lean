import KhawwamConductor
import OAI.NumberTheory.RankCircuits.XL.Classic.Mirror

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
