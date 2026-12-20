import KhawwamCovariance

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
