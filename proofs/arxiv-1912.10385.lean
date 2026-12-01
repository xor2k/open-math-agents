import OMAStatements.S_arxiv_1912_10385

open OMA.S_arxiv_1912_10385

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι _ parent sourceArrows sourcePaths rank hPaths hRank hStage
  have stripWidth (i : ι) :
      width sourcePaths rank i - previous parent (width sourcePaths rank) i =
        sourceArrows i + previous parent rank i - rank i := by
    have hPaths_i := hPaths i
    cases hParent : parent i with
    | none =>
      simpa [width, previous, hParent] using
        congrArg (fun paths => paths - rank i) hPaths_i
    | some j =>
      have hRank_i := hRank i
      have hRank_j := hRank j
      have hStage_i := hStage i
      simp [width, previous, hParent] at hPaths_i hStage_i ⊢
      omega
  simp only [Boxes, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  rw [stripWidth i, Nat.mul_comm]
