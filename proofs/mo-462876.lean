import OMAStatements.S_mo_462876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_462876.A]
  · rw [Matrix.charpoly_fin_two]
    simp [OMA.S_mo_462876.A]
    rw [show (Polynomial.C (2:ℚ)) = 2 from rfl]; ring
