import OldestOpen.Khawwam.PositiveRank

namespace OldestOpen.Khawwam

theorem real_cube_surjective : Function.Surjective (fun x : ℝ => x ^ 3) := by
  intro a
  have root (b : ℝ) (hb : 0 ≤ b) : ((b ^ (1 / 3 : ℝ)) ^ 3) = b := by
    rw [← Real.rpow_mul_natCast hb]
    norm_num
  by_cases ha : 0 ≤ a
  · exact ⟨a ^ (1 / 3 : ℝ), root a ha⟩
  · refine ⟨-((-a) ^ (1 / 3 : ℝ)), ?_⟩
    dsimp
    rw [neg_pow, root (-a) (by linarith)]
    norm_num

noncomputable def realCubeOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3)
    (Odd.strictMono_pow (by decide : Odd 3)) real_cube_surjective

@[simp] theorem realCubeOrderIso_apply (x : ℝ) : realCubeOrderIso x = x ^ 3 := rfl

/-- The real affine Mordell locus is a line via its y-coordinate. This is not
an isomorphism of elliptic-curve groups or a statement about infinity. -/
noncomputable def realLocusHomeomorph (B : ℝ) : RealMordellLocus B ≃ₜ ℝ where
  toFun p := p.val.2
  invFun y := ⟨(realCubeOrderIso.symm (y ^ 2 - B), y), by
    have h := realCubeOrderIso.apply_symm_apply (y ^ 2 - B)
    simp only [realCubeOrderIso_apply] at h
    dsimp
    linarith⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      apply realCubeOrderIso.injective
      rw [realCubeOrderIso.apply_symm_apply, realCubeOrderIso_apply]
      linarith [p.property]
    · rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((realCubeOrderIso.symm.toHomeomorph.continuous).comp
      ((continuous_id.pow 2).sub continuous_const)).prodMk continuous_id

theorem realLocus_connected (B : ℝ) : ConnectedSpace (RealMordellLocus B) :=
  (realLocusHomeomorph B).symm.surjective.connectedSpace
    (realLocusHomeomorph B).symm.continuous

theorem realLocus_pathConnected (B : ℝ) : PathConnectedSpace (RealMordellLocus B) :=
  (realLocusHomeomorph B).symm.pathConnectedSpace

end OldestOpen.Khawwam
