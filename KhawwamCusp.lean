import KhawwamSixteen
noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open Auto Classic CongruenceSubgroup ModularForm UpperHalfPlane
open scoped Real MatrixGroups

variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

theorem width_shift (hf : (f 1).At (Gamma1 N)) (x : ZMod D) (n : ℕ) :
    Music.note n (ux D x.val • f) = Music.note n f * psi D (x*n) := by
  let b := (x.val:ℚ)/D
  have hq : QG.upper (-(x.val:ℚ)/D) = (QG.upper b)⁻¹ := by
    apply QG.ext
    simp [b,neg_div,GL2.upper_neg]
  have hr : rational (QG.upper b) = Umat b := by
    apply Units.ext
    rw [rational_val, Umat, val_B (by norm_num : (0:ℚ) < 1*1)]
    rfl
  have he : ((ux D x.val • f) 1).val = (f 1).val ∣[(2:ℤ)] (Umat b) := by
    change (f (1 * ux D (↑x.val)) ).val = _
    simp only [ux,Int.cast_natCast,hq,one_mul]
    rw [← mul_one (irat _),Sect.equiv,Tone.val_inv_smul,hr]
  have hx : Complex.exp (2*π*Complex.I*b) = psi D x := by
    unfold psi
    rw [AddChar.zmodChar_apply,← Complex.exp_nat_mul]
    congr 1
    dsimp [b]
    push_cast
    ring
  have hs : Score ((ux D x.val • f) 1).val
      (fun i => Music.notes f i * Complex.exp (2*π*Complex.I*b)^i) := he.symm ▸ (Tone.score hf).shift b
  rw [Music.note_eq,Music.notes_apply,Tone.plays hs]
  change Music.note n f * _ = _
  rw [hx,mul_comm x,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]

namespace Two
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Weight.Descent

theorem freq_first (hf : (f 1).At (Gamma1 N)) :
    Music.note 1 (freq (1:R) f) = 16 * Music.note 1 f := by
  rw [freq_apply,map_sum]
  have h (x : R) :
      Music.note 1 (w (x * -1) • ux 16 x.val • f) = Music.note 1 f := by
    rw [map_smul,width_shift hf,smul_eq_mul,Nat.cast_one,mul_one,
      mul_comm (Music.note 1 f),← mul_assoc,← AddChar.map_add_eq_mul,mul_neg,mul_one,
      neg_add_cancel,AddChar.map_zero_eq_one,one_mul]
  change (∑ x : R, Music.note 1 (w (x * -1) • ux 16 x.val • f)) = _
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  norm_num

theorem at_lower (hN : N = 16^2*T) (hf : Music.Flagged N f) (y : ℤ) :
    ((ly 16 T y • f) 1).At (Gamma1 N) := by
  rw [Tone.at_iff]
  intro γ hγ
  have hg : sgK γ ∈ (Level.gamma0 N).ka :=
    Level.ka_mono (Level.gamma1_le_gamma0 N) ((sgK_mem_gamma1 N γ).mpr hγ)
  have hd : 16 ∣ N := by rw [hN,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hc := (Gamma1_mem ..).mp hγ
  have ha : (KA.res 16 (sgK γ)).a = 1 := by
    rw [res_sgK,sg_a, ← map_intCast (ZMod.castHom hd (ZMod 16)), hc.1, map_one]
  have hb : (KA.res 16 (sgK γ)).d = 1 := by
    rw [res_sgK,sg_d, ← map_intCast (ZMod.castHom hd (ZMod 16)), hc.2.1, map_one]
  have he := move hN hf (sgK γ) hg 0 0 y y (by simp) (by rw [ha,hb])
  simp only [xy,ux_zero,one_mul] at he
  rw [← Sect.equiv,irat_sgQ,mul_one,← one_mul (ig _),← Sect.shift_apply,he]

theorem first_lower {c : R → ℂ} (hN : N = 16^2*T) (hf : Music.Flagged N f)
    (hc : coeffs T f c) (j : ℕ) :
    Music.note 1 (ly 16 T j • f) = c j * Music.note 1 f := by
  have h := proj1 hc j
  unfold L at h
  rw [ly_period hN hf (↑(j:R).val) j (by rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val])] at h
  have e := congrArg (Music.note 1) h
  rw [freq_first (at_lower hN hf _),map_smul _ (c _),freq_first hf.sheet.tone,smul_eq_mul,
    mul_left_comm (c _)] at e
  exact mul_left_cancel₀ (by norm_num : (16:ℂ) ≠ 0) e

theorem conj_lower [Sys.Euler] [QGalois] {c : R → ℂ} (hN : N = 16^2*T)
    (ha : A.Pervasive) (hf : Music.Lead A N f) (hn : f ≠ 0) (hc : coeffs T f c)
    (σ : Gal(ℂ/ℚ)) (u : (ZMod N)ˣ) (hu : Cyclo σ u) :
    c (↑(↑u⁻¹ : ZMod N).val) = σ (c 1) := by
  let a := (Music.note 1 f)⁻¹
  have h1 := hf.first hn ha
  let g : Weight.Forms 0 N := ((a • f) 1).cuspForm (Music.Sheet.tone (hf.level.sheet.smul a))
    ((hf.cusp.smul a) 1)
  have ht : Twinned σ g g := by
    apply twinned_iff.mpr
    intro n
    have hh : coeff g n = (A.coeff n:ℂ) := by
      change (qExpansion 1 ((a • f) 1).val).coeff n = _
      rw [← Tone.notes_eq (Music.Sheet.tone (hf.level.sheet.smul a))]
      change Music.note n (a • f) = _
      rw [map_smul,smul_eq_mul,hf.melody hn ha n]
      unfold a
      field_simp
    rw [hh,map_intCast]
  let t := (16:ℤ)*T
  have hs (j : ℕ) : slashCoeff g (shear (t*j)) N = c j := by
    have hly : ly 16 T j = ly 16 (T*j) 1 := by
      unfold ly
      congr 2
      push_cast
      ring
    have he : (g : ℍ → ℂ) ∣[Weight.wt 0] (shear (t*j)) =
        a • ((ly 16 T j • f) 1).val := by
      have hg : (g : ℍ → ℂ) = a • (f 1).val := by
        change Tone.val ((a • f) 1) = _
        rw [Sect.smul_apply,map_smul]
      rw [hly,ly_eval,hg,SL_smul_slash,Int.natCast_mul,← mul_assoc]
      norm_num [t]
    have hw : HasQ 1 ((ly 16 T j • f) 1).val (Music.notes (ly 16 T j • f)) :=
      Tone.score (at_lower hN hf.level j)
    have hh := slashQ g (shear (t*j))
    rw [he] at hh
    have h := hh.unique ((hw.smul a).widen (NeZero.pos N)) (Nat.cast_pos.mpr (NeZero.pos N)) N
    rw [if_pos (dvd_refl N),Nat.div_self (NeZero.pos N)] at h
    rw [h,← Music.note_eq,first_lower hN hf.level hc]
    unfold a
    field_simp
  let j := (↑u⁻¹ : ZMod N).val
  have he : Twists u (shear (t*↑(1:ℕ))) (shear (t*j)) := by
    constructor <;> simp [shear,j]
  have hh := (slashQ g _).unique (ht.slash hu he) (Nat.cast_pos.mpr (NeZero.pos N)) N
  rw [hs,hs,Nat.cast_one] at hh
  exact hh

end Two
end OldestOpen.Khawwam.Orbit
