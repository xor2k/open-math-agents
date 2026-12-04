import OMAStatements.S_arxiv_2602_08153

open OMA.S_arxiv_2602_08153

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08153.main := by
  intro r c₁ c₂
  apply Prod.ext
  all_goals
    simp [contactOrder]
    ring
