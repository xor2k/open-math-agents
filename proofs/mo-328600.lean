import OMAStatements.S_mo_328600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  have hdet : (!![x, 0; 0, x] : Matrix (Fin 2) (Fin 2) ℂ).det = x ^ 2 := by
    simp [Matrix.det_fin_two, sq]
  refine ⟨hdet, ?_, ?_⟩
  · intro hx
    rw [hdet]
    exact pow_ne_zero 2 hx
  · simp [mul_eq_zero]
    tauto
