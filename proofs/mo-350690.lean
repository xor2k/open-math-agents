import OMAStatements.S_mo_350690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x h
  have h2 : HasDerivAt (fun t : ℝ => t ^ n) ((n:ℝ) * x ^ (n-1)) x := by simpa using hasDerivAt_pow n x
  have h3 := h2.unique h
  have : x ^ (n-1) = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exfalso; have : (n:ℝ) ≠ 0 := by positivity
      exact this h
    · exact h
  have := pow_eq_zero_iff (n := n-1) (a := x) (by omega) |>.mp this
  subst this
  exact zero_pow (by omega)
