import OMAStatements.S_arxiv_2008_05389

open scoped BigOperators
open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05389.main := by
  intro r t φ i hr ht _ _ hφ
  have hlinear : Tendsto (fun n : ℕ => (n : ℝ) * (2 / r)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos (by positivity) hr)
  apply tendsto_atTop_mono _ hlinear
  intro n
  calc
    (n : ℝ) * (2 / r) = ∑ _k ∈ Finset.range n, (2 / r) := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n,
        ((∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j)) +
          2 / (r * Real.cos (φ (i (k + 1))))) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have htime : 0 ≤ ∑ j ∈ Finset.Ico (i k) (i (k + 1)), (t (j + 1) - t j) :=
        Finset.sum_nonneg fun j _ => sub_nonneg.mpr (ht.monotone (Nat.le_succ j))
      have hcos := Real.cos_pos_of_mem_Ioo (hφ k)
      have hdenom : r * Real.cos (φ (i (k + 1))) ≤ r :=
        mul_le_of_le_one_right hr.le (Real.cos_le_one _)
      have hrecip : 2 / r ≤ 2 / (r * Real.cos (φ (i (k + 1)))) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hr hcos) hdenom
      exact hrecip.trans (le_add_of_nonneg_left htime)
