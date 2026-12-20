import KhawwamCovariance
import KhawwamDescent

noncomputable section
namespace OldestOpen.Khawwam.Orbit
open OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open Auto Classic CongruenceSubgroup ModularForm UpperHalfPlane
open scoped Real MatrixGroups

variable {N D T : ℕ} [NeZero N] [NeZero D] {f : Music} {A : Atlas}

def psi (D : ℕ) [NeZero D] : AddChar (ZMod D) ℂ :=
  AddChar.zmodChar D (Complex.isPrimitiveRoot_exp D (NeZero.ne D)).pow_eq_one

theorem psi_prim : (psi D).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root D (Complex.isPrimitiveRoot_exp D (NeZero.ne D))

theorem shift_note (hf : Music.Flagged N f) (x : ZMod D) (n : ℕ) :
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
      (fun i => Music.notes f i * Complex.exp (2*π*Complex.I*b)^i) := he.symm ▸ hf.sheet.score.shift b
  rw [Music.note_eq,Music.notes_apply,Tone.plays hs]
  change Music.note n f * _ = _
  rw [hx,mul_comm x,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]

abbrev line (D T : ℕ) [NeZero D] (f : Music) := part (psi D) (tile D T f) 1 0

theorem line_note (hf : Music.Flagged N f) (T : ℕ) (n : ℕ) :
    Music.note n (line D T f) =
      (if (n : ZMod D) = 1 then (D:ℂ) else 0) * Music.note n f := by
  unfold line part
  rw [map_sum]
  have hh (x : ZMod D) : Music.note n (psi D (x * -1) • tile D T f x 0) =
      psi D (x*((n:ZMod D)-1)) * Music.note n f := by
    simp only [tile,xy,ZMod.val_zero,Nat.cast_zero,ly_zero,mul_one,map_smul,smul_eq_mul,
      shift_note hf]
    rw [mul_comm (Music.note n f),← mul_assoc,← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hh]
  rw [← Finset.sum_mul,AddChar.sum_mulShift _ psi_prim, ZMod.card]
  simp [sub_eq_zero,apply_ite Nat.cast]

theorem line_at (hN : N = D^2*T) (hf : Music.Flagged N f) :
    (line D T f 1).At (Gamma1 N) := by
  rw [Tone.at_iff]
  intro γ hγ
  have hg : sgK γ ∈ (Level.gamma0 N).ka :=
    Level.ka_mono (Level.gamma1_le_gamma0 N) ((sgK_mem_gamma1 N γ).mpr hγ)
  have hd : D ∣ N := by rw [hN,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hc := (Gamma1_mem ..).mp hγ
  have ha : (KA.res D (sgK γ)).a = 1 := by
    rw [res_sgK,sg_a, ← map_intCast (ZMod.castHom hd (ZMod D)), hc.1, map_one]
  have hb : (KA.res D (sgK γ)).d = 1 := by
    rw [res_sgK,sg_d, ← map_intCast (ZMod.castHom hd (ZMod D)), hc.2.1, map_one]
  have he : ig (sgK γ) • line D T f = line D T f := by
    unfold line part
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_comm (ig _)]
    simp only [tile,ZMod.val_zero,Nat.cast_zero]
    exact congrArg (_ • ·) (move hN hf (sgK γ) hg x.val x.val 0 0 (by rw [ha,hb]) (by simp))
  rw [← Sect.equiv,irat_sgQ,mul_one,← one_mul (ig _),← Sect.shift_apply,he]

theorem line_cusp (hf : Music.Cusp f) : Music.Cusp (line D T f) :=
  Music.Cusp.sum _ (fun _ _ => (hf.move _).smul _)

theorem line_nonzero [Sys.Euler] (ha : A.Pervasive) (hf : Music.Lead A N f)
    (hn : f ≠ 0) (hN : N = D^2*T) : (line D T f 1).val ≠ 0 := by
  intro h
  have hz := line_note (D:=D) hf.level T 1
  have ht : line D T f 1 = 0 := Tone.val_inj (h.trans (map_zero Tone.val).symm)
  rw [Music.note_eq,Music.notes_apply,ht,map_zero] at hz
  exact (mul_ne_zero (by exact_mod_cast NeZero.ne D : (D:ℂ) ≠ 0) (hf.first hn ha))
    (by simpa using hz.symm)

theorem ly_eval (g : Music) (D T : ℕ) :
    ((ly D T 1 • g) 1).val = (g 1).val ∣[Weight.wt 0] (shear ((D:ℤ)*T)) := by
  have hq : QG.lower (-(D:ℚ)*T*(↑(1:ℤ))) = (sgQ (shear ((D:ℤ)*T)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    let γ := shear ((D:ℤ)*T)
    change QG.lower _ * sgQ γ = 1
    ext <;> simp <;> simp [γ,shear] <;> ring
  change (g (1 * ly D T 1)).val = _
  rw [one_mul, ly, hq, ← mul_one (irat _), Sect.equiv,Tone.val_inv_sgQ]
  rfl

end OldestOpen.Khawwam.Orbit
