import OMAStatements.S_mo_421235

open OMA.S_mo_421235

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sample, Fin.sum_univ_four]
  · simp [sample, Fin.sum_univ_four]
    norm_num
  · intro n w
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel_left₀ _ hn]
    fin_cases w <;> simp [sample] <;> norm_num
