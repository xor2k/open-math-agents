import OMAStatements.S_arxiv_1811_06188

open OMA.S_arxiv_1811_06188

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := by
  intro n τ weight
  have windingProjection (i : Fin (n + 2)) :
      SemidirectProduct.rightHom (strandWinding τ i) = Multiplicative.ofAdd 1 := by
    simp only [strandWinding, map_mul, map_list_prod, List.map_map, Function.comp_def,
      map_inv, crossing, seam, SemidirectProduct.rightHom_inl,
      SemidirectProduct.rightHom_inr, inv_one, List.prod_map_one, one_mul, mul_one]
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    ← Multiplicative.toAdd.injective.eq_iff]
  simp only [translation, map_list_prod, List.map_ofFn, Function.comp_def, map_zpow,
    windingProjection, List.prod_ofFn, toAdd_prod, toAdd_zpow, toAdd_ofAdd, zsmul_one,
    toAdd_one]
  rfl
