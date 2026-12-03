import OMAStatements.S_arxiv_2306_09230

open OMA.S_arxiv_2306_09230

-- A zero factor forces the entire product to vanish, adapted from `ww_zero` in proofs/oeis-a069932.lean.
private theorem dimYstar_zero_of_factor {h : ℚ} {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hz : (((i : ℚ) - 1) * (1 - (-6 / h)) - 4) *
      (((i : ℚ) - 2) * (1 - (-6 / h)) - 5) *
      (((i : ℚ) - 2) * (1 - (-6 / h)) - 6) = 0) :
    dimYstar h k = 0 := by
  unfold dimYstar dimY
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hi, hik⟩)
    (by rw [hz, zero_div]))

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro k hk
    exact ⟨dimYstar_zero_of_factor (i := 5) (by omega) (by omega) (by norm_num),
      dimYstar_zero_of_factor (i := 6) (by omega) (by omega) (by norm_num),
      dimYstar_zero_of_factor (i := 4) (by omega) (by omega) (by norm_num),
      dimYstar_zero_of_factor (i := 6) (by omega) (by omega) (by norm_num),
      dimYstar_zero_of_factor (i := 7) (by omega) (by omega) (by norm_num)⟩
  · decide +kernel
  · decide +kernel
