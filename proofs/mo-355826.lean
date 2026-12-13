import OMAStatements.S_mo_355826
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OMA.solution : type_of% @OMA.S_mo_355826.main := by
  intro n R1 R2 Ric T h1 h2
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  trans ∑ k : Fin n, ∑ p : Fin n, Ric p k * T k p
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h1]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h2]
