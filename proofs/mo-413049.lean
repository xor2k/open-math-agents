import OMAStatements.S_mo_413049

open Set OMA.S_mo_413049

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g _hG hD hcompact hsub hf hg hboundary
  let δ := sInf (modulusGap f g '' frontier D)
  have hgap : ContinuousOn (modulusGap f g) (closure D) :=
    ((hf.continuousOn.mono hsub).norm.sub (hg.continuousOn.mono hsub).norm)
  have hfrontier : IsCompact (frontier D) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hminimum (hne : (frontier D).Nonempty) :
      0 < δ ∧ ∀ z ∈ frontier D, δ ≤ modulusGap f g z := by
    obtain ⟨z, hz, hvalue, hlower⟩ :=
      hfrontier.exists_sInf_image_eq_and_le hne (hgap.mono frontier_subset_closure)
    change δ = modulusGap f g z at hvalue
    rw [hvalue]
    exact ⟨sub_pos.mpr (hboundary z hz), hlower⟩
  refine ⟨?_, ?_, ?_⟩
  · change IsCompact (closure D ∩ modulusGap f g ⁻¹' Iic (δ / 2))
    exact hcompact.of_isClosed_subset
      (hgap.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic) inter_subset_left
  · rintro z ⟨hz, hle⟩
    by_contra hzD
    have hzfront : z ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨hz, hzD⟩
    obtain ⟨hpos, hlower⟩ := hminimum ⟨z, hzfront⟩
    change modulusGap f g z ≤ δ / 2 at hle
    linarith [hlower z hzfront]
  · intro z hz hzero
    have hnonneg : 0 ≤ δ := by
      rcases (frontier D).eq_empty_or_nonempty with hempty | hne
      · simp [δ, hempty, Real.sInf_empty]
      · exact (hminimum hne).1.le
    refine ⟨subset_closure hz, ?_⟩
    change modulusGap f g z ≤ δ / 2
    rw [modulusGap, add_eq_zero_iff_eq_neg.mp hzero, norm_neg, sub_self]
    exact div_nonneg hnonneg (by norm_num)
