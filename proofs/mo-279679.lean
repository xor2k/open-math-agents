import OMAStatements.S_mo_279679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hr hs
  refine le_min ?_ ?_
  · calc _ ≤ ‖x‖*‖g‖ := real_inner_le_norm x g
      _ ≤ r*‖g‖ := by gcongr
  · have : inner ℝ x g = inner ℝ c g + inner ℝ (x-c) g := by rw [← inner_add_left]; simp
    rw [this]
    have := real_inner_le_norm (x-c) g
    nlinarith [norm_nonneg g, mul_le_mul_of_nonneg_right hs (norm_nonneg g)]
