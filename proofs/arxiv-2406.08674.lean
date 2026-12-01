import OMAStatements.S_arxiv_2406_08674
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open OMA.S_arxiv_2406_08674 (internalDegree)

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ internalEdges externalDegree
  have hcount : ∑ v : V, internalDegree internalEdges v = 2 * internalEdges.card := by
    unfold internalDegree
    rw [Multiset.sum_count_eq_card (fun v _ => Finset.mem_univ v)]
    simp only [Multiset.card_add, Multiset.card_map, two_mul]
  have hdegrees : ∑ v : V, (internalDegree internalEdges v : ℝ) =
      2 * (internalEdges.card : ℝ) := by
    rw [← Nat.cast_sum, hcount, Nat.cast_mul, Nat.cast_ofNat]
  simp only [← Finset.mul_sum, Nat.cast_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdegrees]
  ring
