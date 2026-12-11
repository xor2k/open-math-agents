import OMAStatements.S_mo_446100

open LieAlgebra LieModule OMA.S_mo_446100

theorem OMA.solution : type_of% @OMA.S_mo_446100.main := by
  intro L _ _ _ _ H _ _
  refine ⟨inferInstance, (LieAlgebra.IsKilling.rootSystem H).nonempty_base,
    fun b i => b.root_mem_span_int i, ?_, ?_, ?_⟩
  · intro x y
    change algebraMap ℝ ℂ ((realRootSystem H).CorootForm x y) = _
    rw [← LieAlgebra.IsKilling.corootForm_rootSystem_eq_killing H]
    simp only [realRootSystem, RootPairing.corootForm_apply_apply, map_sum, map_mul,
      RootPairing.restrictScalars_toLinearMap_apply_apply,
      RootPairing.restrictScalars_coe_root]
  · intro x y
    exact LinearMap.isSymm_def.mp (realRootSystem H).flip.rootForm_symmetric _ _
  · intro x hx
    apply (realRootSystem H).flip.rootForm_pos_of_ne_zero
    · simp [RootPairing.rootSpan]
    · exact fun h => hx ((realRootSystem H).flip.PolarizationEquiv.symm.injective
        (h.trans (map_zero _).symm))
