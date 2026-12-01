import OMAStatements.S_arxiv_1802_08329

open OMA.S_arxiv_1802_08329

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  by_cases h : m ≤ i ∨ n < m
  · simp only [fitting, if_pos h, Ideal.map_top]
  · simp only [fitting, if_neg h, Ideal.map_span]
    apply congrArg Ideal.span
    ext x
    constructor
    · rintro ⟨rows, cols, rfl⟩
      exact ⟨(A.submatrix rows cols).det, ⟨rows, cols, rfl⟩,
        (Ideal.Quotient.mk I).map_det (A.submatrix rows cols)⟩
    · rintro ⟨_, ⟨rows, cols, rfl⟩, rfl⟩
      exact ⟨rows, cols, ((Ideal.Quotient.mk I).map_det (A.submatrix rows cols)).symm⟩
