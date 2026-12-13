import OMAStatements.S_mo_497047

theorem OMA.solution : type_of% @OMA.S_mo_497047.main := by
  intro R _
  have eval (f : R ≃ₗ[R] R) (x : R) : f x = x * f 1 := by
    simpa only [smul_eq_mul, mul_one] using f.map_smul x (1 : R)
  let u : (R ≃ₗ[R] R) → Rˣ := fun f =>
    ⟨f 1, f.symm 1, by rw [← eval, f.symm_apply_apply],
      by rw [← eval, f.apply_symm_apply]⟩
  refine ⟨{ toFun := u
            invFun := fun a => LinearEquiv.smulOfUnit (M := R) a
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }, fun _ => rfl⟩
  · intro f
    apply LinearEquiv.ext
    intro x
    change f 1 * x = f x
    rw [mul_comm, ← eval]
  · intro a
    apply Units.ext
    change (a : R) * 1 = a
    exact mul_one _
  · intro f g
    apply Units.ext
    change f (g 1) = f 1 * g 1
    rw [eval f (g 1), mul_comm]
