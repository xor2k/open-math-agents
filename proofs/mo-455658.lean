import OMAStatements.S_mo_455658

open scoped nonZeroDivisors TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hf
  have hi : Function.Injective (TensorProduct.mk R K M 1) := by
    apply (IsLocalizedModule.injective_iff_isRegular R⁰ _).mpr
    intro c
    exact Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero c.prop))
  have hinj : Function.Injective f := by
    intro x y h
    apply hi
    apply hf
    change f.baseChange K (1 ⊗ₜ[R] x) = f.baseChange K (1 ⊗ₜ[R] y)
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h]
  exact ⟨hinj, LinearMap.ker_eq_bot.mpr hinj⟩
