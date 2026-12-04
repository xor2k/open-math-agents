import OMAStatements.S_arxiv_2008_10597

open OMA.S_arxiv_2008_10597

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10597.main := by
  intro Q n
  unfold twoIndexQ
  ring
