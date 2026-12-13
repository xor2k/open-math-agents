import OMAStatements.S_mo_195535
import Mathlib.Tactic

open OMA.S_mo_195535 Filter

theorem OMA.solution : type_of% @OMA.S_mo_195535.main := by
  have mass (n : ℕ) :
      (∑ j ∈ Finset.range n, (blockEdge j - 1 / 2)) = blockEdge n * (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, blockEdge, Nat.cast_succ]
      field_simp
      <;> ring
  have edge_sum (n : ℕ) :
      -blockEdge n = (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
    induction n with
    | zero => simp [blockEdge]
    | succ n ih =>
      rw [blockEdge, neg_sub, Finset.sum_range_succ, mul_add (1 / 2 : ℝ), ← ih, div_mul_eq_div_div]
      ring
  refine ⟨?_, edge_sum, ?_⟩
  · intro k
    rw [mass, Nat.cast_succ, mul_div_cancel_right₀ _ (by positivity)]
  · intro M
    obtain ⟨n, hn⟩ :=
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop (2 * M))).exists
    refine ⟨n, ?_⟩
    rw [edge_sum]
    change 2 * M < ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) at hn
    linarith
