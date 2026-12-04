import OMAStatements.S_mo_300559
open OMA.S_mo_300559

theorem OMA.solution : type_of% @OMA.S_mo_300559.main := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![7, 2; 2, 7]
  let v : Fin 3 → Fin 2 → ℝ :=
    ![![1 / 3, 2 / 3], ![1 / 2, 1 / 2], ![2 / 3, 1 / 3]]
  let lam : Fin 3 → ℝ := ![5, 9 / 2, 5]
  refine ⟨A, v, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrFun h (0 : Fin 2)
      norm_num [v] at h0
  · intro j
    refine ⟨?_, ?_, lam j, ?_, ?_⟩
    · intro i
      fin_cases j <;> fin_cases i <;> norm_num [v]
    · fin_cases j <;> norm_num [v, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [lam]
    · funext i
      fin_cases j <;> fin_cases i <;>
        norm_num [A, v, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Pi.smul_apply, smul_eq_mul]
