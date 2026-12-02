import OMAStatements.S_mo_150238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun b => ⟨max 0 (-b + 1), le_max_left _ _, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_150238.M, OMA.S_mo_150238.N, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_150238.M, OMA.S_mo_150238.N, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [OMA.S_mo_150238.N]
  · simp [OMA.S_mo_150238.N]
    have := le_max_right 0 (-b + 1)
    linarith
