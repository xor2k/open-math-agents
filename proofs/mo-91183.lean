import OMAStatements.S_mo_91183

open OMA.S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  let x : Fin 3 → ℝ × ℝ := ![(1, 0), (2, 0), (2, 1)]
  let u : Fin 3 → ℝ := ![1 / 3, 2 / 3, 2 / 3]
  let z : Fin 3 → ℝ := ![1, 2, 2]
  have hz : loss (column x) z = 0 := by
    norm_num [loss, column, Fin.sum_univ_succ, x, z]
  have hsqrt : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hproduct (i : Fin 3) :
      (u i * Real.sqrt 3) * (u 0 * Real.sqrt 3) = u i := by
    have hu0 : u 0 = 1 / 3 := rfl
    rw [hu0]
    calc
      u i * Real.sqrt 3 * (1 / 3 * Real.sqrt 3) = u i * ((Real.sqrt 3)^2 / 3) := by
        ring
      _ = u i := by rw [hsqrt, div_self (by norm_num : (3 : ℝ) ≠ 0), mul_one]
  refine ⟨x, u, z, 3, 1, ?_, by norm_num, ?_, by norm_num, ?_, hz, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x] at h
  · norm_num [Fin.sum_univ_succ, u]
  · intro i
    fin_cases i <;> norm_num [column, x, u]
  · rw [hz]
    simp only [loss, hproduct]
    norm_num [column, Fin.sum_univ_succ, x, u]
