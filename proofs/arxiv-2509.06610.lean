import OMAStatements.S_arxiv_2509_06610

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hev htrace hnoniso hp hμ hτ
  have trace_sub : (∑ i, (ev i - 1)) = 0 := by
    simp [Finset.sum_sub_distrib, htrace]
  have sums_eq : (∑ i, (1 / ev i - 1) ^ 2 * ev i) = ∑ i, (1 / ev i - 1) := by
    calc
      (∑ i, (1 / ev i - 1) ^ 2 * ev i) = ∑ i, ((1 / ev i - 1) + (ev i - 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [(hev i).ne']
        ring
      _ = ∑ i, (1 / ev i - 1) := by rw [Finset.sum_add_distrib, trace_sub, add_zero]
  have sum_pos : 0 < ∑ i, (1 / ev i - 1) ^ 2 * ev i := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (sq_nonneg _) (hev i).le
    · obtain ⟨i, hi⟩ := hnoniso
      have hterm : 1 / ev i - 1 ≠ 0 := by
        intro h
        apply hi
        simpa using ((div_eq_iff (hev i).ne').mp (sub_eq_zero.mp h)).symm
      exact ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hterm) (hev i)⟩
  have hdenom : 2 * μ ≠ 0 := mul_ne_zero (by norm_num) hμ.ne'
  rw [← sums_eq, mul_left_inj' sum_pos.ne', neg_inj,
    div_eq_div_iff hdenom hτ.ne', eq_div_iff hp.ne', one_mul, mul_comm p τ]
