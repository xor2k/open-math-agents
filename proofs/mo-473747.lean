import OMAStatements.S_mo_473747
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro n f x
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) i) = fun t => f x i + t * f (Pi.single i 1) i := by
    funext t
    simp [map_add, map_smul, add_comm]
  rw [h]
  simp [LinearMap.toMatrix_apply]
