import KhawwamOrbit
import Mathlib.Data.Nat.Prime.Basic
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
