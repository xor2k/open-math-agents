import OMAStatements.S_mo_303032
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_303032

theorem prp {K : Type} [Field K] (q : K) :
    P * R q * P = !![q, 0, 0, 0; 0, 0, 1, 0; 0, 1, q - q⁻¹, 0; 0, 0, 0, q] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, R, Matrix.mul_apply, Fin.sum_univ_four]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_303032.main := by
  intro K _ q hq
  rw [OMA_Helpers.prp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_303032.R, Matrix.mul_apply, Fin.sum_univ_four, hq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_303032.R, Matrix.mul_apply, Fin.sum_univ_four, hq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, hq]
  · constructor
    · intro h
      have h1 := congrFun (congrFun h 1) 1
      simp [OMA.S_mo_303032.R] at h1
      have h2 : q = q⁻¹ := by linear_combination -h1
      field_simp at h2
      exact h2
    · intro h
      have h2 : q - q⁻¹ = 0 := by
        field_simp
        linear_combination h
      rw [OMA.S_mo_303032.R, h2]
