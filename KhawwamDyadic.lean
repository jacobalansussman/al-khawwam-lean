import KhawwamPhase
import KhawwamCusp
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
