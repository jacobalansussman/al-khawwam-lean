import KhawwamHigh
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof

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
    norm_num [orbitCap] at h
    exact (by decide : ¬ (3*3 ≡ 1 [MOD 2^4]))
      (cubic_restriction ha hf hn ⟨2,hp⟩ 3 h 3 (by change Nat.Coprime 3 (2^4); decide))
  by_cases h3 : p = 3
  · subst p
    norm_num [orbitCap] at h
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
