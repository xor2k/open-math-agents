import OMAStatements.S_arxiv_1912_05363

open OMA.S_arxiv_1912_05363

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05363.main := by
  intro R inst P gamma Gamma hg hG
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (-gamma) ^ 2 * (-Gamma) = gamma ^ 2 * (-Gamma) := by ring
      _ = _ := by
        rw [hg]
        ring
  · calc
      (-gamma) * (-Gamma) ^ 2 = (-gamma) * Gamma ^ 2 := by ring
      _ = _ := by
        rw [hG]
        ring
  · ring
  · ring
  · ring
  · ring
