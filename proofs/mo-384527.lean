import OMAStatements.S_mo_384527
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  intro m n P
  apply Set.ext
  intro z
  simp only [Set.mem_setOf_eq, map_sum, map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [sq_eq_zero_iff]
