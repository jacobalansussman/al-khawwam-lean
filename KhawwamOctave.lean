import KhawwamSectors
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
