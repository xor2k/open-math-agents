import OMAStatements.S_mo_401288
import Mathlib

open OMA.S_mo_401288 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H]
  · ext i j
    fin_cases i <;> fin_cases j <;> (simp [E, H]; try norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;> (simp [F, H]; try norm_num)
  · intro A hA
    have htr : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hA
    have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H, h11]
