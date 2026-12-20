import OldestOpen.Khawwam.Coordinates

/-!
Executable exhaustive search for the positive branches of Al-Khawwam 26 and 27.
The termination argument explicitly consumes existence. This is not a decision
procedure: it does not supply a nonexistence branch or establish existence from BSD.
-/
namespace OldestOpen.Khawwam

def cubeSquareAt (n : ℚ) (k : ℕ) : Option (CubeSquareWitness n) :=
  (Encodable.decode (α := ℚ × ℚ) k).bind fun p => checkCubeSquare n p.1 p.2

def twoCubesAt (n : ℚ) (k : ℕ) : Option (TwoCubesWitness n) :=
  (Encodable.decode (α := ℚ × ℚ) k).bind fun p => checkTwoCubes n p.1 p.2

theorem checkCubeSquare_success_iff (n x y : ℚ) :
    (checkCubeSquare n x y).isSome = true ↔ 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 2 = n := by
  unfold checkCubeSquare
  split_ifs <;> simp_all

theorem checkTwoCubes_success_iff (n x y : ℚ) :
    (checkTwoCubes n x y).isSome = true ↔ 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 3 = n := by
  unfold checkTwoCubes
  split_ifs <;> simp_all

/-- Every actual positive rational solution occurs in the effective enumeration. -/
theorem cubeSquare_has_success (n : ℚ) (h : HasCubeSquare n) :
    ∃ k, (cubeSquareAt n k).isSome = true := by
  rcases h with ⟨x, y, hx, hy, he⟩
  refine ⟨Encodable.encode (x, y), ?_⟩
  simp [cubeSquareAt, checkCubeSquare, hx, hy, he]

theorem twoCubes_has_success (n : ℚ) (h : HasTwoCubes n) :
    ∃ k, (twoCubesAt n k).isSome = true := by
  rcases h with ⟨x, y, hx, hy, he⟩
  refine ⟨Encodable.encode (x, y), ?_⟩
  simp [twoCubesAt, checkTwoCubes, hx, hy, he]

theorem cubeSquare_has_success_iff (n : ℚ) :
    (∃ k, (cubeSquareAt n k).isSome = true) ↔ HasCubeSquare n := by
  constructor
  · rintro ⟨k, hk⟩
    let w := (cubeSquareAt n k).get hk
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩
  · exact cubeSquare_has_success n

theorem twoCubes_has_success_iff (n : ℚ) :
    (∃ k, (twoCubesAt n k).isSome = true) ↔ HasTwoCubes n := by
  constructor
  · rintro ⟨k, hk⟩
    let w := (twoCubesAt n k).get hk
    exact ⟨w.x, w.y, w.x_pos, w.y_pos, w.equation⟩
  · exact twoCubes_has_success n

/-- Constructive unbounded search, terminating given the explicit existence proof.
The proof is erased; the code searches for the first successful rational pair. -/
def findCubeSquare (n : ℚ) (h : HasCubeSquare n) : CubeSquareWitness n :=
  (cubeSquareAt n (Nat.find (cubeSquare_has_success n h))).get
    (Nat.find_spec (cubeSquare_has_success n h))

def findTwoCubes (n : ℚ) (h : HasTwoCubes n) : TwoCubesWitness n :=
  (twoCubesAt n (Nat.find (twoCubes_has_success n h))).get
    (Nat.find_spec (twoCubes_has_success n h))

theorem findCubeSquare_sound (n : ℚ) (h : HasCubeSquare n) :
    0 < (findCubeSquare n h).x ∧ 0 < (findCubeSquare n h).y ∧
      (findCubeSquare n h).x ^ 3 + (findCubeSquare n h).y ^ 2 = n :=
  ⟨(findCubeSquare n h).x_pos, (findCubeSquare n h).y_pos, (findCubeSquare n h).equation⟩

theorem findTwoCubes_sound (n : ℚ) (h : HasTwoCubes n) :
    0 < (findTwoCubes n h).x ∧ 0 < (findTwoCubes n h).y ∧
      (findTwoCubes n h).x ^ 3 + (findTwoCubes n h).y ^ 3 = n :=
  ⟨(findTwoCubes n h).x_pos, (findTwoCubes n h).y_pos, (findTwoCubes n h).equation⟩

end OldestOpen.Khawwam
