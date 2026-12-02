import OMAStatements.S_mo_345726
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  let u : ℝ := (1 + Real.sqrt 5) / 2
  have hsqrt : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : u ^ 2 - u - 1 = 0 := by
    dsimp [u]
    nlinarith only [hsqrt]
  have hint : IsIntegral ℤ u := by
    refine ⟨X ^ 2 - (X + C (1 : ℤ)), monic_X_pow_sub ?_, ?_⟩
    · rw [degree_X_add_C]
      decide
    · simpa using (show u ^ 2 - (u + 1) = 0 by linarith only [hu])
  have hinv : u - 1 = u⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    nlinarith only [hu]
  refine ⟨u, ⟨1 / 2, 1 / 2, ?_⟩, hint, ?_, ?_, ?_⟩
  · dsimp [u]
    push_cast
    ring
  · rw [← hinv]
    exact hint.sub (isIntegral_one : IsIntegral ℤ (1 : ℝ))
  · dsimp [u]
    linarith only [hsqrt_gt]
  · dsimp [u]
    linarith only [hsqrt_gt]
