import OMAStatements.S_mo_87934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87934.main := by
  intro e x y he he2 hx hy h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have a : (1 - e) * x ≤ y := by
    apply le_of_sq_le_sq _ hy
    nlinarith [mul_nonneg (mul_nonneg he (by linarith : (0:ℝ) ≤ 1 - e)) hx2]
  have b : y ≤ (1 + e) * x := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) hx)
    nlinarith [mul_nonneg (mul_nonneg he (by linarith : (0:ℝ) ≤ 1 + e)) hx2]
  refine ⟨a, b, ?_⟩
  have c := mul_le_mul_of_nonneg_left a (by linarith : (0:ℝ) ≤ 1 + 2 * e)
  have d := mul_nonneg (mul_nonneg he (by linarith : (0:ℝ) ≤ 1 - 2 * e)) hx
  nlinarith
