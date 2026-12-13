import OMAStatements.S_mo_473987

theorem OMA.solution : type_of% @OMA.S_mo_473987.main := by
  refine ⟨fun X _ f hf hnd => ?_, fun X _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine ⟨OnePoint.isOpen_range_coe.preimage hf, ?_⟩
    rw [← OnePoint.compl_infty, Set.preimage_compl, ← interior_eq_empty_iff_dense_compl]
    exact Set.eq_empty_of_subset_empty (hnd ▸ interior_mono subset_closure)
  · exact fun U V hU hV hUV =>
      ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hUV hU hV
  · refine ⟨fun U hU => ?_⟩
    have hdisj : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
    have hcl := h U (closure U)ᶜ hU isClosed_closure.isOpen_compl hdisj
    exact isClosed_compl_iff.mp (closure_subset_iff_isClosed.mp hcl.subset_compl_left)
