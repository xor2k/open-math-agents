import OMAStatements.S_arxiv_1908_01366
open OMA.S_arxiv_1908_01366
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_01366.main := by
  intro P Q _ _ α
  exact ⟨Over.mapPullbackAdj (nerveMap α.toFunctor)⟩
