import OMAStatements.S_arxiv_1812_00047

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_00047.main := by
  intro K _ _ n x y hx hy
  have factor (i : Fin n) :
      (y i - x i) / (4 * x i * y i) =
        (1 / 2 : K) * (1 / (2 * x i) - 1 / (2 * y i)) := by
    field_simp [hx i, hy i]
    ring
  calc
    _ = ∏ i, (1 / 2 : K) * (1 / (2 * x i) - 1 / (2 * y i)) :=
      Finset.prod_congr rfl fun i _ => factor i
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_sub]
