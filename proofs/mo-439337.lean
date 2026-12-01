import OMAStatements.S_mo_439337

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_439337.main := by
  intro γ γ' c _ hperiod hderiv
  apply Set.Subset.antisymm
  · rintro p ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rintro p ⟨t, ht⟩
    have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
    have hcompact : IsCompact (Set.range γ) := by
      rw [← hperiod.image_Icc zero_lt_one 0]
      exact isCompact_Icc.image hcont
    obtain ⟨q, ⟨s, rfl⟩, hmin⟩ :=
      hcompact.exists_isMinOn (Set.range_nonempty γ) (continuous_const.dist continuous_id).continuousOn
    have hdist (u : ℝ) : dist p (γ s) ≤ dist p (γ u) := hmin (Set.mem_range_self u)
    have hlocal : IsLocalMin (fun u : ℝ => ‖p - γ u‖ ^ 2) s :=
      Filter.Eventually.of_forall fun u => by
        simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg (hdist u) 2
    have hzero := hlocal.hasDerivAt_eq_zero ((hderiv s).const_sub p).norm_sq
    exact ⟨s, (hdist t).trans ht, by simpa [inner_neg_right] using hzero⟩
