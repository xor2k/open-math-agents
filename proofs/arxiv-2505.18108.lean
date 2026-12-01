import OMAStatements.S_arxiv_2505_18108

open OMA.S_arxiv_2505_18108

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  dsimp only
  refine ⟨?_, Ideal.Quotient.factor_surjective _⟩
  unfold adoIdeal
  refine iInf_mono fun m => sup_le_sup_left ?_ _
  exact Ideal.span_singleton_le_span_singleton.mpr
    (Polynomial.eval₂_dvd _ _ (Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m.val) ℤ))
