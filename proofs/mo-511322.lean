import OMAStatements.S_mo_511322

theorem OMA.solution : type_of% @OMA.S_mo_511322.main := by
  intro M Riem _ _ _ _ _ D hd
  obtain ⟨g, hg, hdisc⟩ := hd.inter_open_nonempty
    (Subtype.val ⁻¹' D.U) (D.U_open.preimage continuous_subtype_val)
    ⟨⟨D.g0, D.g0_mem_Riemc⟩, D.g0_mem_U⟩
  obtain ⟨φ, hφ⟩ := D.transport g.val hg
  have hc : IsDiscrete (D.crit g.val) := isDiscrete_iff_discreteTopology.mpr hdisc
  apply D.S_nondiscrete
  apply isDiscrete_iff_discreteTopology.mp
  exact (hc.preimage φ.continuous.continuousOn φ.injective).mono
    (Set.image_subset_iff.mp hφ)
