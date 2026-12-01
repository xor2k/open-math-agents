import OMAStatements.S_arxiv_2404_05306

open OMA.S_arxiv_2404_05306
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306.main := by
  intro n k m E _ _ i j K _ _ _ _ f _ hfactor
  have zero_iff (t : Parameters E → ℝ) :
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det = 0 ↔
        ∃ l, MvPolynomial.eval t (f l) = 0 := by
    have hdet : ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det =
        ∏ l, MvPolynomial.eval t (f l) := by
      calc
        _ = MvPolynomial.eval t
            ((covariancePolynomial E).submatrix (Fin.cons i K) (Fin.cons j K)).det :=
          ((MvPolynomial.eval t).map_det _).symm
        _ = _ := by rw [hfactor, map_prod]
    rw [hdet, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and]
  ext A
  constructor
  · rintro ⟨hpos, ⟨t, rfl⟩, hzero⟩
    obtain ⟨l, hl⟩ := (zero_iff t).mp hzero
    exact ⟨Set.mem_iUnion.mpr ⟨l, t, hl, rfl⟩, hpos⟩
  · rintro ⟨hUnion, hpos⟩
    obtain ⟨l, t, hl, rfl⟩ := Set.mem_iUnion.mp hUnion
    exact ⟨hpos, ⟨t, rfl⟩, (zero_iff t).mpr ⟨l, hl⟩⟩
