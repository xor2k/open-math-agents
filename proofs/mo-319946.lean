import OMAStatements.S_mo_319946

open OMA.S_mo_319946
open scoped RealInnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 1)

private noncomputable def tiltedQuadratic (v x : E) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2 + ⟪x, v⟫

private theorem tiltedQuadratic_uniformlyConvex (v : E) :
    IsUniformlyConvex 2 1 (tiltedQuadratic v) := by
  intro x z α hα
  have ha : 0 ≤ α := hα.1
  have hb : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  simp only [tiltedQuadratic, Real.rpow_two, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    inner_add_left, real_inner_smul_left, real_inner_smul_right]
  apply le_of_eq
  ring

private theorem tiltedQuadratic_conjugate (v : E) :
    fenchelConjugate (tiltedQuadratic v) = fun y => (1 / 2) * ‖y - v‖ ^ 2 := by
  funext y
  unfold fenchelConjugate
  -- Completing the square gives an upper bound attained at y - v.
  have completeSquare (x : E) :
      ⟪x, y⟫ - tiltedQuadratic v x =
        (1 / 2) * ‖y - v‖ ^ 2 - (1 / 2) * ‖x - (y - v)‖ ^ 2 := by
    rw [norm_sub_sq_real x (y - v), inner_sub_right, tiltedQuadratic]
    ring
  apply IsGreatest.csSup_eq
  refine ⟨⟨y - v, ?_⟩, ?_⟩
  · simp [completeSquare]
  · rintro _ ⟨x, rfl⟩
    simp only [completeSquare]
    exact sub_le_self _ (by positivity)

private theorem tiltedQuadratic_gradient (v y : E) :
    gradient (fenchelConjugate (tiltedQuadratic v)) y = y - v := by
  rw [tiltedQuadratic_conjugate]
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual :
      (1 / 2 : ℝ) • (2 : ℕ) • (innerSL ℝ (y - v)).comp (ContinuousLinearMap.id ℝ E) =
        InnerProductSpace.toDual ℝ E (y - v) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [smul_apply, two_nsmul, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul]
    ring
  rw [← hdual]
  exact (hasFDerivAt_sub_const (𝕜 := ℝ) (x := y) v).norm_sq.const_mul (1 / 2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c, _, hc⟩ := h 1 2 1 (by norm_num) (by norm_num)
  let v : E := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hclose (x : E) :
      |tiltedQuadratic 0 x - tiltedQuadratic v x| ≤ 1 * ‖x‖ := by
    have hdiff : tiltedQuadratic 0 x - tiltedQuadratic v x = -⟪x, v⟫ := by
      simp only [tiltedQuadratic, inner_zero_right]
      ring
    rw [hdiff, abs_neg]
    simpa [hv] using abs_real_inner_le_norm x v
  have hzero := hc (tiltedQuadratic 0) (tiltedQuadratic v) 1
    (tiltedQuadratic_uniformlyConvex 0) (tiltedQuadratic_uniformlyConvex v)
    (by norm_num) hclose 0
  rw [tiltedQuadratic_gradient, tiltedQuadratic_gradient] at hzero
  norm_num [hv] at hzero
