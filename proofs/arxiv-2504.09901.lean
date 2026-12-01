import OMAStatements.S_arxiv_2504_09901

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  -- The vectors give the angles in units of π / 6.
  refine ⟨fun i => ![2, 1, 1, 3, 1, 1] i * (Real.pi / 6),
    fun i => ![1, 2, 2, 2, 2, 2] i * (Real.pi / 6),
    fun i => ![3, 3, 3, 1, 3, 3] i * (Real.pi / 6),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [Real.pi_pos]
  all_goals
    simp only [Matrix.cons_val]
    ring
