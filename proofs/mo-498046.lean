import OMAStatements.S_mo_498046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498046.main := by
  intro t r s hr hs
  have h0 : r ≠ 0 := by
    rintro rfl
    have h1 : (1 : ℂ) = 0 := by linear_combination -hr
    exact one_ne_zero h1
  have h1 : 1 + r ≠ 0 := by
    intro h
    have : r = -1 := by linear_combination h
    subst this
    have h1 : (1 : ℂ) = 0 := by linear_combination hr
    exact one_ne_zero h1
  have key : s ^ 3 - (t : ℂ) * s ^ 2 - ((t : ℂ) + 3) * s - 1
      = (s - r) * (s + 1 / (1 + r)) * (s + (1 + r) / r) := by
    field_simp
    linear_combination (s ^ 2 + s) * hr
  rw [key] at hs
  have hr' : r ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) := IntermediateField.mem_adjoin_simple_self ℚ r
  have h1' : (1 + r) ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) := add_mem (one_mem _) hr'
  rcases mul_eq_zero.mp hs with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have : s = r := by linear_combination h
      rw [this]; exact hr'
    · have : s = -(1 / (1 + r)) := by linear_combination h
      rw [this]; exact neg_mem (by rw [one_div]; exact inv_mem h1')
  · have : s = -((1 + r) / r) := by linear_combination h
    rw [this]; exact neg_mem (div_mem h1' hr')
