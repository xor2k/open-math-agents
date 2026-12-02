import OMAStatements.S_arxiv_2503_08975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_08975.main := by
  unfold OMA.S_arxiv_2503_08975.infinite OMA.S_arxiv_2503_08975.finite OMA.S_arxiv_2503_08975.remaining
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
