import OMAStatements.S_mo_386697
import Mathlib

open OMA.S_mo_386697 in
theorem OMA.solution : type_of% @OMA.S_mo_386697.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r A i j
    simp only [coxeterProd, Matrix.transpose_apply]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    simp [cartanB2, cartanC2] at h1
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [coxeterProd, cartanB2, cartanC2]
  · decide
  · simp [Fin.sum_univ_succ, poincareB2, lengthCountB2]
    try ring
  · simp [poincareB2]
    try norm_num
  · decide
