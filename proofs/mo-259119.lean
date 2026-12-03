import OMAStatements.S_mo_259119
import Mathlib

private lemma cos_int_mul_add_two_pi (k : ℤ) (x : ℝ) :
    Real.cos ((k : ℝ) * (x + 2 * Real.pi)) = Real.cos ((k : ℝ) * x) := by
  have h : (k : ℝ) * (x + 2 * Real.pi) = (k : ℝ) * x + k * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi]

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; ext n; congr 1; ext m
    rw [cos_int_mul_add_two_pi]
  · congr 1; ext n; congr 1; ext m
    rw [mul_neg, Real.cos_neg]
  · congr 1; ext n; congr 1; ext m
    rw [cos_int_mul_add_two_pi]
  · congr 1; ext n; congr 1; ext m
    rw [mul_neg, Real.cos_neg]
