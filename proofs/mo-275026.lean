import OMAStatements.S_mo_275026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  have h_int : ∀ u : ℝ, (∫ z in u..(1 : ℝ), z) = (1 ^ 2 - u ^ 2) / 2 := fun u => integral_id
  refine ⟨fun u _ _ => ?_, ?_⟩
  · rw [h_int u]
    nlinarith [sq_nonneg (u - 1 / 3)]
  · rw [h_int (1 / 3)]
    norm_num
