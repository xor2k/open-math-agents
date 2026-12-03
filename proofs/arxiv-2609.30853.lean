import OMAStatements.S_arxiv_2609_30853

open OMA.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e h_nonneg h_initial h_recurrence
  have h_initial_small : e 0 ≤ (1 / 8 : ℝ) :=
    h_initial.trans (by norm_num)
  have h_bounds : ∀ n : ℕ, e n ≤ (1 / 8 : ℝ) ∧
      e n ≤ (1 / 2 : ℝ)^n * e 0 := by
    intro n
    induction n with
    | zero =>
        exact ⟨h_initial_small, by simp⟩
    | succ n ih =>
        have h_scale : 4 * e n ≤ (1 / 2 : ℝ) := by
          linarith [ih.1]
        have h_step : e (n + 1) ≤ e n * (1 / 2 : ℝ) := by
          calc
            e (n + 1) ≤ 4 * (e n)^2 := h_recurrence n
            _ = e n * (4 * e n) := by ring
            _ ≤ e n * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left h_scale (h_nonneg n)
        constructor
        · change e (n + 1) ≤ (1 / 8 : ℝ)
          linarith [h_step, ih.1]
        · change e (n + 1) ≤ (1 / 2 : ℝ)^(n + 1) * e 0
          calc
            e (n + 1) ≤ e n * (1 / 2 : ℝ) := h_step
            _ ≤ ((1 / 2 : ℝ)^n * e 0) * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right ih.2 (by norm_num)
            _ = (1 / 2 : ℝ)^(n + 1) * e 0 := by
              rw [pow_succ]
              ring
  exact fun n => (h_bounds n).2
