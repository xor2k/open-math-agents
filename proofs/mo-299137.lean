import OMAStatements.S_mo_299137

open OMA.S_mo_299137

theorem OMA.solution : type_of% @OMA.S_mo_299137.main := by
  intro injective
  let inclusion : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have one_mem : (1 : ℝ) ∈ boundaries := by
    apply Submodule.subset_span
    refine ⟨inclusion, ?_⟩
    change (1 : ℝ) - 0 = 1
    exact sub_zero 1
  have one_maps_to_zero : boundaries.mkQ (1 : ℝ) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact one_mem
  exact one_ne_zero (injective (one_maps_to_zero.trans (map_zero boundaries.mkQ).symm))
