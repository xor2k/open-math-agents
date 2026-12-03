import OMAStatements.S_mo_115992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => 2*t) (g := fun _ => (1:ℝ)) (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_const_mul, integral_id]; simp
    ring
  · intro x h0 h1
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1/2)]
  · rw [abs_of_neg] <;> norm_num
