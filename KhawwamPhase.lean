import KhawwamSixteen

noncomputable section
namespace OldestOpen.Khawwam.Orbit.Two
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic
variable {N T : ℕ} [NeZero N] {f : Music} {A : Atlas}

def S := w 2 + w (-2)

theorem wne (a : R) : w a ≠ 0 := by
  have h := w.map_add_eq_mul a (-a)
  rw [add_neg_cancel,AddChar.map_zero_eq_one] at h
  exact left_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)

theorem w8 : w 8 = -1 := by
  have hn : w 8 ≠ 1 := by
    intro h
    exact (by decide : (8:R) ≠ 0) ((psi_prim.zmod_char_eq_one_iff 16 _).mp h)
  have h : w 8*w 8 = 1 := by rw [← AddChar.map_add_eq_mul,show (8:R)+8=0 by decide,
    AddChar.map_zero_eq_one]
  exact (sq_eq_one_iff.mp (by rw [sq,h] : w 8 ^ 2 = 1)).resolve_left hn

theorem Sne : S ≠ 0 := by
  intro h
  have he : w 2 = -w (-2) := eq_neg_of_add_eq_zero_left h
  have h4 : w 4 = -1 := by
    have heq := congrArg (fun a : ℂ => a*w 2) he
    rw [neg_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,neg_add_cancel,
      AddChar.map_zero_eq_one,show (2:R)+2=4 by decide] at heq
    exact heq
  have h8 : w 8 = 1 := by
    rw [show (8:R)=4+4 by decide,AddChar.map_add_eq_mul,h4]; norm_num
  exact (by norm_num : (-1:ℂ) ≠ 1) (w8.symm.trans h8)

theorem even_zero (hN : N = 16^2*T) (hf : Music.Lead A N f) (ht : even T)
    (a : R) (ha : even a) : freq a (L T 1 • f) = 0 := by
  have h : U 8 • L T 1 • f = -(L T 1 • f) := by
    have he := (show ∀ t : R, even t →
      8+t*8*8*1-8 = 0 ∧ 1*(1-t*8*1)-1=0 by decide) _ ht
    rw [← action hN hf.level 8 8 1 1 he.1 he.2,
      show U 8 • f = -f by simpa [U,show (8:R).val=8 by decide] using half_upper hN hf,smul_neg]
  have e := freqU hN hf.level 8 1 a
  rw [h,map_neg,show 8*a=0 from ha,AddChar.map_zero_eq_one,one_smul] at e
  have he : (2:ℂ) • freq a (L T 1 • f) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem expand {c : R → ℂ} {K : ℂ} {B : R} (hN : N = 16^2*T)
    (hf : Music.Lead A N f) (ht : even T) (hB : odd B)
    (hc : coeffs T f c) (hK : ∀ y : R, odd y → c y = K*w (B*y)) :
    S • (L T 1 • f) = K • (U (B+2) • f + U (B-2) • f) := by
  apply all_freq (D:=16)
  intro a
  rw [map_smul _ S,map_smul _ K,map_add,show freq a (U (B+2) • f) = _ from freq_ux hN hf.level (B+2) a,
    show freq a (U (B-2) • f) = _ from freq_ux hN hf.level (B-2) a]
  rcases (show ∀ a : R, even a ∨ odd a by decide) a with ha|ha
  · have h8 : ux 16 (↑(8:R).val) • f = -f := by
      rw [show (8:R).val=8 by decide, Nat.cast_ofNat,half_upper hN hf]
    rw [even_zero hN hf ht a ha,even_freq hN hf.level 8 a h8 ha]
    simp
  obtain ⟨he,ho⟩ := (show ∀ a : R, odd a → a*a^3=1 ∧ odd (a^3) by decide) _ ha
  have e := hc a (a^3)
  rw [he,hK _ ho] at e
  rw [e,smul_smul S,← add_smul,smul_smul K]
  congr 1
  unfold S
  rw [mul_left_comm,add_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  rcases pair_check B a hB ha with ⟨h,j⟩|⟨h,j⟩
  · rw [h,j]
  · rw [h,j,add_comm (w _)]

theorem sign {c : R → ℂ} {K : ℂ} (hN : N = 16^2*T) (hf : Music.Lead A N f)
    (hn : freq (1:R) f ≠ 0) (ht : even T) (b : R) (hb : odd b)
    (hc : coeffs T f c) (hK : ∀ y : R, odd y → c y = K*w ((b+T)*y))
    (h2 : L T 2 • f = U (2*b) • f) : K^2=1 := by
  let B := b+(T:R)
  have ht1 := expand hN hf ht (misc_check _ _ ht hb).1 hc hK
  have t1 (s : R) : freq (1:R) (L T 1 • U s • f) =
      (K*w (phase T b s)) • freq (1:R) f := by
    obtain ⟨hx,hy,ho⟩ := factor_check _ s ht
    rw [action hN hf.level _ _ _ _ hx hy, projX hN hf.level hc,hK _ ho,phase,
      AddChar.map_add_eq_mul,mul_left_comm (w _)]
  have t2 : freq (1:R) (L T 1 • L T 1 • f) = w (2*b) • freq (1:R) f := by
    rw [Ladd hN hf.level,one_add_one_eq_two,h2]
    simpa only [U,w,mul_one] using freq_ux hN hf.level (2*b) 1
  have e := congrArg (fun g : Music => freq (1:R) (L T 1 • g)) ht1
  rw [smul_comm (L T 1) S,smul_comm (L T 1) K,smul_add,map_smul _ S,t2,map_smul _ K,
    map_add,t1,t1,← add_smul,smul_smul,smul_smul] at e
  have es := (smul_left_injective ℂ hn) e
  have hsum : w (phase T b (B+2)) + w (phase T b (B-2)) = w (2*b)*S := by
    unfold S B
    rw [mul_add,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    rcases phase_check _ _ ht hb with ⟨h,j⟩|⟨h,j⟩
    · rw [h,j]
    · rw [h,j,add_comm]
  apply mul_right_cancel₀ (mul_ne_zero (wne (2*b)) Sne)
  rw [one_mul,← hsum]
  change S * w (2*b) = K * (K * w (phase T b (B+2)) + K * w (phase T b (B-2))) at es
  rw [← mul_add,← mul_assoc,hsum,mul_comm S] at es
  rw [hsum,sq]
  exact es.symm

end OldestOpen.Khawwam.Orbit.Two
