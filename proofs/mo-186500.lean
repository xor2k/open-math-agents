import OMAStatements.S_mo_186500
import Mathlib

open OMA.S_mo_186500

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · norm_num [A, Matrix.det_fin_two]
  · norm_num [B, Matrix.det_fin_two]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [B] at h00
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
