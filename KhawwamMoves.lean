import OAI.NumberTheory.RankCircuits.XL.Classic.Finale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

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
