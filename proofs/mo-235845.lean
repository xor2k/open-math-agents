import OMAStatements.S_mo_235845

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius h_int h_dist h_uniq r
  dsimp only
  have h_mem : α + (r : ℂ) ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
    apply IntermediateField.add_mem
    · exact IntermediateField.subset_adjoin ℚ ({α} : Set ℂ) rfl
    · exact IntermediateField.algebraMap_mem _ r
  have h_q_monic : ((minpoly ℚ α).comp (X - C r)).Monic := by
    exact (minpoly.monic h_int).comp (monic_X_sub_C r) (by simp)
  have h_q_aeval : aeval (α + (r : ℂ)) ((minpoly ℚ α).comp (X - C r)) = 0 := by
    rw [aeval_comp]
    have h_sub : aeval (α + (r : ℂ)) (X - C r) = α := by
      simp [aeval_X, aeval_C]
    rw [h_sub, minpoly.aeval]
  have h_q_irred : Irreducible ((minpoly ℚ α).comp (X - C r)) := by
    have h_irred := minpoly.irreducible h_int
    let e : ℚ[X] ≃+* ℚ[X] :=
      { toFun := fun p => p.comp (X - C r)
        invFun := fun p => p.comp (X + C r)
        left_inv := fun p => by dsimp only; rw [comp_assoc]; simp
        right_inv := fun p => by dsimp only; rw [comp_assoc]; simp
        map_mul' := fun p q => mul_comp p q (X - C r)
        map_add' := fun p q => add_comp }
    exact (MulEquiv.irreducible_iff (f := e.toMulEquiv)).mpr h_irred
  have h_q_eq : (minpoly ℚ α).comp (X - C r) = minpoly ℚ (α + (r : ℂ)) :=
    minpoly.eq_of_irreducible_of_monic h_q_irred h_q_aeval h_q_monic
  have h_deg : ((minpoly ℚ α).comp (X - C r)).natDegree = (minpoly ℚ α).natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have h_dist' : dist (α + (r : ℂ)) (center + (r : ℂ)) < radius := by
    simpa [dist_add_right] using h_dist
  refine ⟨h_mem, h_q_eq, h_deg, h_dist', ?_⟩
  intro z hz hzq
  have hz' : dist (z - (r : ℂ)) center < radius := by
    have h_eq : z - (r : ℂ) - center = z - (center + (r : ℂ)) := by ring
    rwa [dist_eq_norm, h_eq, ← dist_eq_norm]
  have hzq' : aeval (z - (r : ℂ)) (minpoly ℚ α) = 0 := by
    simpa [aeval_comp] using hzq
  have hz_eq := h_uniq (z - (r : ℂ)) hz' hzq'
  exact eq_add_of_sub_eq hz_eq
