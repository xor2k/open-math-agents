import OMAStatements.S_mo_466990

open scoped InnerProductSpace ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_466990.main := by
  intro X H _ _ _ _ _ _ feature B hB hfeature test htest
  let T₀ : H →ₗ[ℝ] C₀(X, ℝ) :=
    { toFun := test
      map_add' := by
        intro h k
        ext x
        simp [htest, inner_add_right]
      map_smul' := by
        intro r h
        ext x
        simp [htest, real_inner_smul_right, smul_eq_mul] }
  have hT₀ (h : H) : ‖T₀ h‖ ≤ B * ‖h‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg h))).2
    intro x
    change ‖test h x‖ ≤ B * ‖h‖
    rw [htest]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hfeature x) (norm_nonneg h))
  let T : H →L[ℝ] C₀(X, ℝ) := T₀.mkContinuous B hT₀
  have hT : ‖T‖ ≤ B := T₀.mkContinuous_norm_le hB hT₀
  let pullback : StrongDual ℝ C₀(X, ℝ) →L[ℝ] StrongDual ℝ H :=
    (ContinuousLinearMap.compL ℝ H C₀(X, ℝ) ℝ).flip T
  let riesz := InnerProductSpace.toDual ℝ H
  let mean : StrongDual ℝ C₀(X, ℝ) →L[ℝ] H :=
    riesz.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp pullback
  have hmean (μ : StrongDual ℝ C₀(X, ℝ)) (h : H) :
      ⟪mean μ, h⟫_ℝ = μ (test h) := by
    change ⟪riesz.symm (μ.comp T), h⟫_ℝ = μ (test h)
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨mean, hmean, ?_, ?_⟩
  · intro μ
    change ‖riesz.symm (μ.comp T)‖ ≤ ‖μ‖ * B
    rw [riesz.symm.norm_map]
    exact (μ.opNorm_comp_le T).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg μ))
  · apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H).flip
    intro ℓ
    obtain ⟨h, rfl⟩ := riesz.surjective ℓ
    change Continuous (fun μ : WeakDual ℝ C₀(X, ℝ) => ⟪h, mean μ.toStrongDual⟫_ℝ)
    simp only [real_inner_comm (mean _), hmean, WeakDual.toStrongDual_apply]
    exact WeakDual.eval_continuous (test h)
