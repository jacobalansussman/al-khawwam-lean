import Mathlib

/-!
Executable arithmetic for the two Al-Khawwām families.
B is the integral constant in Y² = X³ + B. Callers must exclude B = 0.
The local table is a computation. Its comparison to p-adic minimal models
is proved in the draft modules culminating in KhawwamTwo.all_local.
-/
namespace OldestOpen.Khawwam.Abel

/-- Remove sixth powers by reducing each prime multiplicity mod 6.
The sign is preserved. This function is only used on nonzero integers. -/
def coreNat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 6)

def divisor6 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 6)

def core (B : ℤ) : ℤ := B.sign * (coreNat B.natAbs : ℤ)

/-- Ogg exponents for sixth-power-free b. See Voutier–Yabuta, Tables 1–3. -/
def exponent2 (b : ℤ) : ℕ :=
  if b % 64 = 16 then 0
  else if b % 4 = 1 ∨ b % 16 = 4 then 2
  else if b % 4 = 3 ∨ b % 16 = 12 ∨ b % 64 = 48 then 4
  else 6

def exponent3 (b : ℤ) : ℕ :=
  if b % 9 = 1 ∨ b % 9 = 8 ∨ b % 243 = 27 ∨ b % 243 = 216 then 2
  else if b % 3 ≠ 0 ∨ b % 243 = 54 ∨ b % 243 = 108 ∨
      b % 243 = 135 ∨ b % 243 = 189 then 3
  else 5

/-- Fast candidate upper bound. Its use requires a level inequality.
The general numerical proof works for ANY proved upper bound. -/
def tableLevel (B : ℤ) : ℕ :=
  let b := core B
  let rs := b.natAbs.primeFactorsList.toFinset.filter (fun p => 3 < p)
  2 ^ exponent2 b * 3 ^ exponent3 b * (rs.prod id) ^ 2

/-- The absolute discriminant of the original short integral equation. -/
def discBound (B : ℤ) : ℕ := 432 * B.natAbs ^ 2

/-- ZMod is finite for a positive modulus. Use the same equation in the
executable count and in the proof of correspondence with affine points. -/
def finiteCount (p : ℕ) [NeZero p] (a₃ a₆ : ZMod p) : ℕ :=
  Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + a₃ * xy.2 = xy.1 ^ 3 + a₆}

def affineCount (b : ℤ) (p : ℕ) : ℕ :=
  if hp : p = 0 then 0 else
    letI : NeZero p := ⟨hp⟩
    finiteCount p 0 (b : ZMod p)

def goodAt (b : ℤ) (p : ℕ) : Bool :=
  if p = 2 then decide (b % 64 = 16)
  else decide (p ≠ 3 ∧ b % (p : ℤ) ≠ 0)

/-- At 2 the good model has trace 0. All remaining bad factors are additive. -/
def traceAt (b : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then 0
  else if goodAt b p then (p : ℤ) - affineCount b p else 0

def detAt (b : ℤ) (p : ℕ) : ℤ :=
  if goodAt b p then (p : ℤ) else 0

theorem trace_good_odd (b : ℤ) (p : ℕ) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hb : b % (p : ℤ) ≠ 0) :
    traceAt b p = (p : ℤ) - affineCount b p ∧ detAt b p = (p : ℤ) := by
  simp [traceAt, detAt, goodAt, h2, h3, hb]

theorem local_two (b : ℤ) :
    traceAt b 2 = 0 ∧ detAt b 2 = (if b % 64 = 16 then 2 else 0) := by
  simp [traceAt, detAt, goodAt]

theorem local_three (b : ℤ) : traceAt b 3 = 0 ∧ detAt b 3 = 0 := by
  norm_num [traceAt, detAt, goodAt]

/-- Finite recursion on the least prime factor. The initial fuel n is ample.
In the correction term only a nonzero determinant can contribute. -/
def recCoeff (tr dt : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 1 then 1 else 0
  | fuel+1, n =>
    if n = 0 then 0
    else if n = 1 then 1
    else
      let p := n.minFac
      let m := n / p
      tr p * recCoeff tr dt fuel m -
        if p ∣ m then dt p * recCoeff tr dt fuel (m / p) else 0

def coeff (B : ℤ) (n : ℕ) : ℤ :=
  let b := core B
  recCoeff (traceAt b) (detAt b) n n

/-- Only local trace / determinant comparisons remain once a target
sequence satisfies the Euler recurrence. -/
theorem recCoeff_eq (tr dt a : ℕ → ℤ) (a0 : a 0 = 0) (a1 : a 1 = 1)
    (step : ∀ p : ℕ, p.Prime → ∀ m : ℕ,
      a (p*m) = tr p * a m - if p ∣ m then dt p * a (m / p) else 0)
    (fuel n : ℕ) (hn : n ≤ fuel) : recCoeff tr dt fuel n = a n := by
  induction fuel generalizing n with
  | zero =>
    have hh : n = 0 := by omega
    subst n
    simp [recCoeff, a0]
  | succ fuel ih =>
    by_cases h0 : n = 0
    · subst n
      simp [recCoeff, a0]
    by_cases h1 : n = 1
    · subst n
      simp [recCoeff, a1]
    have hp := Nat.minFac_prime h1
    have hl : n / n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
    have hm : n / n.minFac ≤ fuel := by omega
    have hd : n / n.minFac / n.minFac ≤ fuel :=
      (Nat.div_le_self _ _).trans hm
    have he := step n.minFac hp (n / n.minFac)
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd n)] at he
    simp only [recCoeff, if_neg h0, if_neg h1, ih _ hm, ih _ hd]
    exact he.symm

theorem coeff_agrees (B : ℤ) (a : ℕ → ℤ) (a0 : a 0 = 0) (a1 : a 1 = 1)
    (step : ∀ p : ℕ, p.Prime → ∀ m : ℕ,
      a (p*m) = traceAt (core B) p * a m -
        if p ∣ m then detAt (core B) p * a (m / p) else 0) :
    coeff B = a := by
  funext n
  exact recCoeff_eq _ _ _ a0 a1 step n n le_rfl

end OldestOpen.Khawwam.Abel
