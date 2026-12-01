import OMAStatements.S_mo_431352

open OMA.S_mo_431352

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hB hBi
  constructor
  · rintro ⟨A, hBA, hA, hAi, hAs⟩
    have hunion : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
    have hBiAi : LinearIndepOn R id (B ∪ (A \ B)) := hunion.symm ▸ hAi
    have hind := (linearIndepOn_id_union_iff Set.disjoint_sdiff_right).1 hBiAi
    have hstable : Stable ρ (A \ B) := by
      rintro g x ⟨hxA, hxB⟩
      refine ⟨hA g x hxA, fun hgxB => hxB ?_⟩
      simpa only [ρ.inv_self_apply] using hB g⁻¹ (ρ g x) hgxB
    refine ⟨Submodule.span R (A \ B), A \ B, ⟨hind.2.2, ?_⟩, hstable, hind.2.1, rfl⟩
    exact codisjoint_iff.mpr (by rw [← Submodule.span_union, hunion, hAs])
  · rintro ⟨N, C, hcompl, hC, hCi, hCs⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · rintro g x (hx | hx)
      · exact Or.inl (hB g x hx)
      · exact Or.inr (hC g x hx)
    · exact hBi.id_union hCi (hCs.symm ▸ hcompl.disjoint)
    · rw [Submodule.span_union, hCs, hcompl.sup_eq_top]
