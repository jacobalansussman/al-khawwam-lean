import KhawwamMatch
import KhawwamProposition

/-! The precise normalization and quantifiers used in the Abel package. -/
noncomputable section
namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits.XL
open Classic OldestOpen.Khawwam.Martin

def normalizedNotes (f : Music) (n : ℕ) :=
  Music.note n f / Music.note 1 f

/-- Martin Prop. 2.1, trace formulation, restricted to the rational
Mordell curves and the specific minimal-level systems we use.
The proof is supplied below. -/
def Prop21ForMordell : Prop :=
  ∀ (B : ℤ), B ≠ 0 → ∀ (A : Atlas), Matches (mordell B ℚ) A → A.Pervasive →
    ∀ (N : ℕ) [NeZero N] (f : Music), Music.Lead A N f → f ≠ 0 →
      ∀ p : ℕ, p.Prime → threshold p ≤ N.factorization p →
        ∃ z : ℂ, IsPrimitiveRoot z (p^depth p (N.factorization p)) ∧
          z + z⁻¹ ∈ coeffField (normalizedNotes f)

theorem prop21_for_mordell [Sys.Euler] : Prop21ForMordell := by
  intro B hn A hm ha N hN f hf hne p hp h
  exact OldestOpen.Khawwam.Orbit.proposition21 ha hf hne p hp h

#check prop21_for_mordell
#print axioms prop21_for_mordell
end OldestOpen.Khawwam.Abel
