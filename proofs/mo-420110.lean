import OMAStatements.S_mo_420110

open OMA.S_mo_420110

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, ?_⟩
  intro x
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
