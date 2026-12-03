import OMAStatements.S_mo_306887
open OMA.S_mo_306887

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  let s : ℝ := ∑ i, a i ^ 2 / l i
  change 0 < 1 / (s + 1 / g) ∧ 1 / (s + 1 / g) ≤ g
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg (a i)) (hl i).le
  have hg' : 0 < 1 / g := one_div_pos.mpr hg
  have hle : 1 / g ≤ s + 1 / g := le_add_of_nonneg_left hs
  refine ⟨one_div_pos.mpr (lt_of_lt_of_le hg' hle), ?_⟩
  simpa [one_div] using (one_div_le_one_div_of_le hg' hle)
