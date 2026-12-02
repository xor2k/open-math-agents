import OMAStatements.S_mo_412914

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have mean_complement : (∑ j, (c - x j)) / (n : ℝ) = c - (∑ j, x j) / n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div]
    rw [mul_comm (n : ℝ) c, mul_div_cancel_right₀ _ hn_pos.ne']
  have covariance :
      (∑ k, (x k - (∑ j, x j) / n) *
        ((c - x k) - (∑ j, (c - x j)) / n)) / (n : ℝ) =
        -((∑ k, (x k - (∑ j, x j) / n) ^ 2) / n) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mean_complement]
    ring
  refine ⟨covariance, ?_⟩
  rw [covariance]
  exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hn_pos.le)
