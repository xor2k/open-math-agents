import OMAStatements.S_mo_351608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  unfold OMA.S_mo_351608.X OMA.S_mo_351608.Y OMA.S_mo_351608.Z
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact Complex.I_ne_zero (by linear_combination (1/2:ℂ)*this)
  · have := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this
  · have := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact Complex.I_ne_zero (by linear_combination (1/2:ℂ)*this)
