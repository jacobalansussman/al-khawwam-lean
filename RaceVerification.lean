import KhawwamNonzeroRace
namespace OldestOpen.Khawwam.RaceVerification
def cubeYes {n : ℚ} : CubeSquareDecision n → Bool
  | .yes _ => true
  | .no _ => false
def twoYes {n : ℚ} : TwoCubesDecision n → Bool
  | .yes _ => true
  | .no _ => false

theorem cube_correct {n : ℚ} (d : CubeSquareDecision n) :
    cubeYes d = true ↔ HasCubeSquare n := by
  cases d with
  | yes w =>
    exact ⟨fun _ => ⟨w.x,w.y,w.x_pos,w.y_pos,w.equation⟩,fun _ => rfl⟩
  | no h =>
    exact ⟨fun h => Bool.noConfusion h,fun hn => (h hn).elim⟩

theorem two_correct {n : ℚ} (d : TwoCubesDecision n) :
    twoYes d = true ↔ HasTwoCubes n := by
  cases d with
  | yes w =>
    exact ⟨fun _ => ⟨w.x,w.y,w.x_pos,w.y_pos,w.equation⟩,fun _ => rfl⟩
  | no h =>
    exact ⟨fun h => Bool.noConfusion h,fun hn => (h hn).elim⟩

theorem cube_entry_correct
    (main : OAI.NumberTheory.BSD.MainStatement) (n : ℚ) (hn : 0<n)
    (probe : OfficialCentralNonzeroProbe (cubeSquareCurve (cubeSquareIntegerInput n:ℚ))) :
    cubeYes (decideCubeSquareRationalFromNonzeroProbe main n hn probe) = true ↔
      ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^2=n := cube_correct _

theorem two_entry_correct
    (main : OAI.NumberTheory.BSD.MainStatement) (n : ℚ) (hn : 0<n)
    (probe : OfficialCentralNonzeroProbe (twoCubesCurve (twoCubesIntegerInput n:ℚ))) :
    twoYes (decideTwoCubesRationalFromNonzeroProbe main n hn probe) = true ↔
      ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^3=n := two_correct _

def falseCert : SemiTest False where
  hit _ := false
  sound _ h := Bool.noConfusion h
  complete h := h.elim

def delayedCert : SemiTest True where
  hit k := decide (k=5)
  sound _ _ := trivial
  complete _ := ⟨5,rfl⟩

#eval raceDecide (fun _ => (none:Option ℕ)) delayedCert
  (fun h => (h trivial).elim) id (fun _ => 42)

#eval raceDecide (fun k => if k=5 then some 7 else none) delayedCert
  (fun h => (h trivial).elim) id (fun _ => (42:ℕ))

#eval raceDecide (cubeSquareAt 2) falseCert
  (fun _ => cubeSquare_has_success 2 ⟨1,1,by norm_num,by norm_num,by norm_num⟩)
  (fun w => (w.x,w.y)) (fun h => h.elim)

#eval raceDecide (twoCubesAt 2) falseCert
  (fun _ => twoCubes_has_success 2 ⟨1,1,by norm_num,by norm_num,by norm_num⟩)
  (fun w => (w.x,w.y)) (fun h => h.elim)

#eval (cubeSquareAt (3/8) (Encodable.encode ((1/2:ℚ),(1/2:ℚ)))).isSome
#eval (twoCubesAt (1/4) (Encodable.encode ((1/2:ℚ),(1/2:ℚ)))).isSome

#print axioms cube_entry_correct
#print axioms two_entry_correct
end OldestOpen.Khawwam.RaceVerification
