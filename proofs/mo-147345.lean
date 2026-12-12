import OMAStatements.S_mo_147345
import Mathlib.Analysis.Calculus.Deriv.Add

theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hH hp heq t
  refine is_const_of_deriv_eq_zero (𝕜 := ℝ) (f := fun s => ∑ i, p s i) ?_ ?_ t 0
  · exact Differentiable.fun_sum (A := fun i s => p s i) (fun i _ => hp i)
  · intro s
    rw [deriv_fun_sum (A := fun i x => p x i) (fun i _ => hp i s)]
    simp only [heq, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hH, zero_mul, Finset.sum_const_zero]
