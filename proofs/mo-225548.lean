import OMAStatements.S_mo_225548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have h1 : ((1 + k ^ 2 : ℝ) : ℂ) * z ^ 2 = 1 := by
    push_cast
    linear_combination h
  have him := congr_arg Complex.im h1
  simp [sq, Complex.mul_im] at him
  have hpos : (0 : ℝ) < 1 + k ^ 2 := by positivity
  rcases him with hk | hmul
  · linarith
  · have hmul' : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.mp hmul' with hre | him0
    · have hre_eq := congr_arg Complex.re h1
      simp [sq, hre, Complex.mul_re] at hre_eq
      nlinarith [sq_nonneg z.im]
    · exact him0
