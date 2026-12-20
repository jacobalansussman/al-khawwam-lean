import KhawwamCovariance
import OAI.NumberTheory.RankCircuits.XL.Classic.Mirror
import OAI.NumberTheory.RankCircuits.XL.Classic.Debut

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
