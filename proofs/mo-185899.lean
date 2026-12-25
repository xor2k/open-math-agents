import OMAStatements.S_mo_185899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185899.main := by
  intro R _ A
  have key : ∀ B : Matrix (Fin 2) (Fin 2) R,
      (A * B).trace - (A.transpose * B).trace =
        (A 0 1 - A 1 0) * (B 1 0 - B 0 1) := by
    intro B
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    ring
  refine ⟨key, fun h => ?_, fun h B => by rw [h]⟩
  have h1 := key !![0, 0; 1, 0]
  rw [h, sub_self] at h1
  have h2 : A 0 1 = A 1 0 := by
    simpa using sub_eq_zero.mp (by simpa using h1.symm : A 0 1 - A 1 0 = 0)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, h2]
