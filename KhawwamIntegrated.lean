import KhawwamBridge
import OAI.NumberTheory.RankCircuits.LT.Coda

/-! Instantiate the modularity inputs. Only BSD remains explicit. -/
namespace OldestOpen.Khawwam.Abel
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL
open scoped OAI.NumberTheory.RankCircuits.XL.Assembly

theorem atlas_input : AtlasInput := by
  intro B hn
  letI : Seed.Might := LT.might
  letI : Gal.TW := Seed.auxiliary
  letI : EC.Spinnaker := EC.spinnaker
  letI : Seed.Octagon := Seed.octagon
  letI : (mordell B ℚ).IsElliptic :=
    cubeSquareCurve_isElliptic (B:ℚ) (by exact_mod_cast hn)
  obtain ⟨A,m,hpoly⟩ := Reef.Ledge.matchPoly (mordell B ℚ)
  exact ⟨A,hpoly,EC.pervasive m,EC.strong m⟩

theorem martin_closed : Prop21ForMordell := prop21_for_mordell

def integrated26 (main : OAI.NumberTheory.BSD.MainStatement)
    (n : ℚ) (hn : 0<n) : CubeSquareDecision n := via26 main atlas_input n hn

def integrated27 (main : OAI.NumberTheory.BSD.MainStatement)
    (n : ℚ) (hn : 0<n) : TwoCubesDecision n := via27 main atlas_input n hn

#print axioms atlas_input
#print axioms martin_closed
#print axioms integrated26
#print axioms integrated27
end OldestOpen.Khawwam.Abel
