import OMAStatements.S_mo_181684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181684.main := by
  intro R _ F hF K
  have h2 : K ^ 2 = 0 := by
    change (-F) ^ 2 = 0
    rw [neg_sq, hF]
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
  · exact pow_eq_zero_of_le (by norm_num) h2
  · change (-F) * F = 0
    linear_combination -hF
  · exact neg_add_cancel F
  · change -F - (-2 : R) * F = F
    ring
  · intro n hn
    exact pow_eq_zero_of_le hn h2
