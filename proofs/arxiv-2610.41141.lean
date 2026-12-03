import OMAStatements.S_arxiv_2610_41141

-- As in Tang's proof of Proposition 2.14, pair both sides with an arbitrary observable.
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141.main := by
  intro X H _ _ _ _ flow koopman acts t x
  apply ext_inner_right (𝕜 := ℝ)
  intro g
  simp only [ContinuousLinearMap.adjoint_inner_left, RKHS.kerFun_inner, acts]
