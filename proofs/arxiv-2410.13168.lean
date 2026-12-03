import OMAStatements.S_arxiv_2410_13168
import Mathlib

open OMA.S_arxiv_2410_13168

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_13168.main := by
  intro W B D S _ _ _ _ Γ n j
  simp only [ConnectedPlainGraph.degree, ConnectedPlainGraph.order,
    ConnectedPlainGraph.firstBetti, ConnectedPlainGraph.defect]
  ring
