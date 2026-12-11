import OMAStatements.S_mo_145356
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Mo145356

open OMA.S_mo_145356
open scoped BigOperators

private theorem variance_bound (p : Fin 32 → ℝ) (hp : (∑ i, p i) = mean) :
    (∑ i, p i * (1 - p i)) + 1 < variance := by
  have hsum : (∑ i, p i * (1 - p i)) ≤
      ∑ i, ((3 / 5 : ℝ) * p i + 1 / 25) := by
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [sq_nonneg (5 * p i - 1)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp] at hsum
  norm_num at hsum
  have hgap : (3 / 5 : ℝ) * mean + 32 / 25 + 1 < variance := by
    have h0 : moment 0 = 144161 := by decide
    have h1 : moment 1 = 887180 := by decide
    have h2 : moment 2 = 6344264 := by decide
    norm_num [variance, mean, h0, h1, h2]
  linarith

end Mo145356

theorem OMA.solution : type_of% @OMA.S_mo_145356.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Mo145356.variance_bound⟩
  · decide +kernel
  · decide +kernel
  · unfold OMA.S_mo_145356.Fits
    decide +kernel
  · unfold OMA.S_mo_145356.FitLowerBound
    decide +kernel
  · decide +kernel
