import OMAStatements.S_arxiv_1910_06843

open OMA.S_arxiv_1910_06843

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α _ _
  ext ⟨i, j⟩
  simp only [Set.mem_preimage, withRectangle, Set.mem_ofPred_eq, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk]
  tauto
