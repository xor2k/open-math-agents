import OMAStatements.S_mo_454742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hac hx1 hx2 hy1 hy2
  have h1 : (a - c) * x = (a - c) * y := by linear_combination (hx1 - hx2) - (hy1 - hy2)
  exact mul_left_cancel₀ (sub_ne_zero.mpr hac) h1
