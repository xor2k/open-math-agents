import OMAStatements.S_mo_352518

open Polynomial

-- The degree-one argument for X + C c is also used in mo-295178.
theorem OMA.solution : type_of% @OMA.S_mo_352518.main := by
  refine ⟨fun c => irreducible_of_degree_eq_one (degree_X_add_C c), ?_,
    fun c => irreducible_of_degree_eq_one (degree_X_add_C c), ?_⟩
  · intro c
    constructor
    · intro hirr
      by_contra! hc
      have hroot : IsRoot (X ^ 2 + C c) (Real.sqrt (-c)) := by
        simp [IsRoot.def, Real.sq_sqrt (neg_nonneg.mpr hc)]
      have hdeg := natDegree_eq_of_degree_eq_some
        (degree_eq_one_of_irreducible_of_root hirr hroot)
      norm_num [natDegree_X_pow_add_C] at hdeg
    · intro hc
      -- A quadratic without a root is irreducible, as in the cubic argument in mse-537719.
      apply irreducible_of_degree_le_three_of_not_isRoot
      · norm_num [natDegree_X_pow_add_C]
      · intro x hx
        have hpos : 0 < x ^ 2 + c := add_pos_of_nonneg_of_pos (sq_nonneg x) hc
        exact hpos.ne' (by simpa [IsRoot.def] using hx)
  · intro c hirr
    have hdeg := natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ hirr)
    norm_num [natDegree_X_pow_add_C] at hdeg
