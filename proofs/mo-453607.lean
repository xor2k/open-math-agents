import OMAStatements.S_mo_453607

open OMA.S_mo_453607

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  constructor
  · simp [rays, Matrix.det_fin_two] <;> ring
  · let invRays : Matrix (Fin 2) (Fin 2) ℤ := !![-1, i; 1, 1 - i]
    refine ⟨⟨rays i, invRays, ?_, ?_⟩, rfl⟩
    all_goals
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [rays, invRays, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
        ring
