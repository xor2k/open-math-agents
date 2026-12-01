import OMAStatements.S_arxiv_1803_09558

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C f) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro g hg
    have hdiv : (p : ℤ) ∣ f.order := by
      refine ⟨g.order, ?_⟩
      rw [← hg, HahnSeries.order_pow, Int.nsmul_eq_mul]
    exact hf (HahnSeries.coeff_order_eq_zero.mp (hsupport f.order hdiv))
  let : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) := ⟨hirr⟩
  exact Field.toIsField _
