import OMAStatements.S_mo_134972

open Matrix Finset OMA.S_mo_134972

theorem OMA.solution : type_of% @OMA.S_mo_134972.main := by
  intro V _ _ A hA _ _
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    · simp [weights, hA.apply, eq_comm]
  · ext i j
    by_cases hij : i = j
    · subst j
      -- The weights to the other vertices cancel the off-diagonal terms of the row sum.
      simp only [submatrix_apply, laplacian, Fintype.sum_option, weights]
      rw [← sum_add_distrib]
      refine sum_eq_single i (fun k _ hk => ?_) (fun hi => (hi (mem_univ i)).elim) |>.trans ?_
      · simp [Ne.symm hk]
      · simp
    · simp [submatrix_apply, laplacian, weights, hij]
  · intro _ i j
    -- Replacing column i by the j-th basis vector selects the permutations sending i to j.
    have hadj : A.adjugate i j = (A.updateCol i (Pi.single j 1)).det := by
      change (A.adjugate)ᵀ j i = _
      rw [adjugate_transpose, adjugate_apply, updateRow_transpose, det_transpose]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, hadj, sum_filter]
    apply congrArg (fun x : ℝ => A.det⁻¹ * x)
    rw [det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [← mul_prod_erase _ _ (mem_univ i), updateCol_self]
    by_cases h : σ i = j
    · simp only [h, if_pos, Pi.single_eq_same, one_mul]
      apply congrArg (fun x : ℝ => Equiv.Perm.sign σ • x)
      exact prod_congr rfl fun k hk => updateCol_ne (ne_of_mem_erase hk)
    · simp [h]
