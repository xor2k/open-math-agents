import OMAStatements.S_mo_286576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286576.main := by
  intro A _ _ _ a x
  have h : (0:ℝ) < 1 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr h
  have hq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h.le
  have h3 : 1 - (x / Real.sqrt (1 + x ^ 2)) ^ 2 = (1 + x ^ 2)⁻¹ := by
    rw [div_pow, hq]
    field_simp
    ring
  refine ⟨?_, ?_, h3, ?_⟩
  · have h1 : IsStrictlyPositive (1 + star a * a) :=
      IsStrictlyPositive.add_nonneg isStrictlyPositive_one (star_mul_self_nonneg a)
    exact h1.isUnit
  · rw [← sq_lt_one_iff_abs_lt_one]
    have : 0 < (1 + x ^ 2)⁻¹ := inv_pos.mpr h
    linarith
  · rw [h3, Real.sqrt_inv]
    field_simp
