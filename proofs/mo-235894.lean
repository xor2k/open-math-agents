import OMAStatements.S_mo_235894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.Chebyshev.T_real_cos]
  norm_cast
