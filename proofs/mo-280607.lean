import OMAStatements.S_mo_280607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have := congrArg (Polynomial.eval (-1 : ℚ)) h
  simp at this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num at this
  · rw [zero_pow (by omega)] at this
    norm_num at this
