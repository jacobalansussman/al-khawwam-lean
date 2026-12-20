import KhawwamBSD
-- Genuine positive fixtures through the actual final entry points, never a fake probe.
#eval OldestOpen.Khawwam.Abel.answer26 (3/8) (by norm_num)
#eval OldestOpen.Khawwam.Abel.answer27 (1/4) (by norm_num)
-- Independently checked witnesses explain the expected true results.
example : ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^2=(3/8:ℚ) := by
  exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num⟩
example : ∃ x y : ℚ, 0<x ∧ 0<y ∧ x^3+y^3=(1/4:ℚ) := by
  exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num⟩
