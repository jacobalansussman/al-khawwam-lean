import KhawwamOctave
noncomputable section
namespace OldestOpen.Khawwam.Orbit.Two
open OAI.NumberTheory.RankCircuits.XL
open Auto Classic

abbrev R := ZMod 16
abbrev w := psi 16
def odd (b : R) : Prop := 8*b=8
def even (b : R) : Prop := 8*b=0
instance (b : R) : Decidable (odd b) := inferInstanceAs (Decidable (8*b=8))
instance (b : R) : Decidable (even b) := inferInstanceAs (Decidable (8*b=0))
def delta (t b : R) := 2-2*b*t
def X (t s : R) := s*(1-t*s+(t*s)^2-(t*s)^3)
def Y (t s : R) := 1+t*s
def phase (t b s : R) := X t s+(b+t)*Y t s

set_option maxHeartbeats 8000000

theorem step_check : ∀ t b : R, even t → odd b → ∀ u : R, odd u →
    let y := u-2*b*t
    let v := (b+t)*delta t b
    v+t*(2*b)*v*y-2*b = 0 ∧ u*(1-t*v*y)-y = 0 ∧ y+2=u+delta t b := by decide

theorem reach_check : ∀ d : R, 4*d=8 → ∀ y : R, odd y →
    ∃ n : Fin 8, y = 1+(n.val:R)*d := by decide

theorem pair_check : ∀ b a : R, odd b → odd a →
    ((2+b*a^3 = (b+2)*a ∧ -2+b*a^3 = (b-2)*a) ∨
     (2+b*a^3 = (b-2)*a ∧ -2+b*a^3 = (b+2)*a)) := by decide

theorem phase_check : ∀ t b : R, even t → odd b →
    let B := b+t
    (phase t b (B+2) = 2*b+2 ∧ phase t b (B-2) = 2*b+(-2)) ∨
    (phase t b (B+2) = 2*b+(-2) ∧ phase t b (B-2) = 2*b+2) := by decide

theorem factor_check : ∀ t s : R, even t →
    X t s+t*s*X t s*1-s = 0 ∧ Y t s*(1-t*X t s*1)-1 = 0 ∧ odd (Y t s) := by decide

theorem misc_check : ∀ t b : R, even t → odd b → odd (b+t) ∧ 4*delta t b = 8 := by decide

variable {N T : ℕ} [NeZero N] {f : Music} {A : Atlas}

def U (x : R) := ux 16 x.val
def L (T : ℕ) (y : R) := ly 16 T y.val

theorem Ladd (hN : N = 16^2*T) (hf : Music.Flagged N f) (y z : R) :
    L T y • L T z • f = L T (y+z) • f := by
  unfold L
  rw [← mul_smul,← ly_add]
  exact ly_period hN hf _ _ (by simp)

theorem action (hN : N = 16^2*T) (hf : Music.Flagged N f) (x X y Y : R)
    (hx : X+T*x*X*y-x = 0) (hy : Y*(1-T*X*y)-y = 0) :
    L T y • U x • f = U X • L T Y • f := by
  unfold U L
  rw [← mul_smul (ux ..)]
  apply exchange hN hf
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa using hx
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa using hy

theorem freqU (hN : N = 16^2*T) (hf : Music.Flagged N f) (x y a : R) :
    freq a (U x • L T y • f) = w (x*a) • freq a (L T y • f) := by
  rw [freq_apply,freq_apply,Finset.smul_sum]
  refine Fintype.sum_bijective _ (AddGroup.addRight_bijective x) _ _ fun z => ?_
  have he := tile_upper hN hf z x y
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,tile,xy,mul_smul] at he
  unfold U L
  rw [he,smul_smul (w (x*a)),← AddChar.map_add_eq_mul]
  congr 2
  ring

def coeffs (T : ℕ) (f : Music) (c : R → ℂ) : Prop :=
  ∀ a s : R, freq a (L T (a*s) • f) = c s • freq a f

theorem proj1 {c : R → ℂ} (hc : coeffs T f c) (y : R) :
    freq (1:R) (L T y • f) = c y • freq (1:R) f := by simpa using hc 1 y

theorem projX {c : R → ℂ} (hN : N = 16^2*T) (hf : Music.Flagged N f)
    (hc : coeffs T f c) (x y : R) :
    freq (1:R) (U x • L T y • f) = (w x * c y) • freq (1:R) f := by
  rw [freqU hN hf,proj1 hc,mul_one,smul_smul]

theorem odd_phase {c : R → ℂ} (hN : N = 16^2*T) (hf : Music.Flagged N f)
    (hn : freq (1:R) f ≠ 0) (hc : coeffs T f c)
    (ht : even T) (b : R) (hb : odd b) (h2 : L T 2 • f = U (2*b) • f) :
    ∃ K : ℂ, ∀ y : R, odd y → c y = K*w ((b+T)*y) := by
  let d := delta T b
  let B := b+(T:R)
  have hd : 4*d=8 := (misc_check _ _ ht hb).2
  have step (u : R) (hu : odd u) : c (u+d) = w (B*d)*c u := by
    let y := u-2*b*T
    obtain ⟨hx,hy,he⟩ := step_check _ _ ht hb u hu
    have hh : L T (u+d) • f = U (B*d) • L T u • f := by
      rw [← show y+2=u+d from he,← Ladd hN hf,h2, action hN hf _ _ _ _ hx hy]
    apply smul_left_injective ℂ hn
    change c _ • freq (1:R) f = _ • freq (1:R) f
    rw [← proj1 hc,hh,projX hN hf hc]
  let K := c 1 * w (-B)
  have powstep (n : ℕ) : c (1+n*d) = K*w (B*(1+n*d)) := by
    induction n with
    | zero =>
      simp only [K,Nat.cast_zero,zero_mul,add_zero,mul_one,mul_assoc,
        ← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
    | succ n ih =>
      have hu : odd (1+(n:R)*d) := by
        unfold odd
        rw [mul_add,mul_one,mul_left_comm (8:R),show 8*d=0 from
          (show ∀ x : R, 4*x=8 → 8*x=0 by decide) d hd,mul_zero,add_zero]
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,step _ hu,ih,mul_left_comm,
        ← AddChar.map_add_eq_mul,← mul_add,add_comm d]
  refine ⟨K, fun y hy => ?_⟩
  obtain ⟨n, rfl⟩ := reach_check d hd y hy
  exact powstep n.val

end OldestOpen.Khawwam.Orbit.Two
