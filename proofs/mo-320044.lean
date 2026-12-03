import OMAStatements.S_mo_320044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have h1 : (∫ t in (0:ℝ)..(Real.pi/2), t) = (Real.pi / 2) ^ 2 / 2 := by
    rw [integral_id]
    ring
  have h2 : (∫ t in (0:ℝ)..(Real.pi/2), t^2) = (Real.pi / 2) ^ 3 / 3 := by
    rw [integral_pow]
    ring
  rw [h1, h2]
  constructor <;> field_simp <;> ring
