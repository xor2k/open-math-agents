import OMAStatements.S_mo_98704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  refine ⟨Matrix.diagonal ![1, Complex.I], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  · intro h
    have := congrFun (congrFun h (0,1)) (0,1)
    simp [OMA.S_mo_98704.averaged, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal, Matrix.kroneckerMap_apply] at this
