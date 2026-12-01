import OMAStatements.S_mo_257897

open OMA.S_mo_257897 Set Filter Topology

private theorem no_zero_dirichlet_mode : ¬ ∃ u, Mode (fun _ => 1) D 0 u := by
  rintro ⟨u, hcont, ⟨x, hx, hux⟩, ⟨h0, hπ⟩, hderiv⟩
  have hflux (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) : HasDerivAt (deriv u) 0 y := by
    simpa only [one_mul, zero_mul, neg_zero] using (hderiv y hy).2
  obtain ⟨c, hc, hcslope⟩ :=
    exists_hasDerivAt_eq_slope u (deriv u) Real.pi_pos hcont
      (fun y hy => (hderiv y hy).1.hasDerivAt)
  have hc0 : deriv u c = 0 := by simpa [h0, hπ] using hcslope
  have hzero (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) : deriv u y = 0 := by
    calc
      deriv u y = deriv u c :=
        isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 Real.pi).isPreconnected
          (fun z hz => (hflux z hz).differentiableAt.differentiableWithinAt)
          (fun z hz => (hflux z hz).deriv) hy hc
      _ = 0 := hc0
  obtain ⟨y, hy, hyslope⟩ :=
    exists_hasDerivAt_eq_slope u (deriv u) hx.1
      (hcont.mono (Icc_subset_Icc_right hx.2.le))
      (fun z hz => (hderiv z ⟨hz.1, hz.2.trans hx.2⟩).1.hasDerivAt)
  rw [hzero y ⟨hy.1, hy.2.trans hx.2⟩, h0, sub_zero, sub_zero] at hyslope
  exact hux ((div_eq_zero_iff.mp hyslope.symm).resolve_right (ne_of_gt hx.1))

theorem OMA.solution : type_of% @OMA.S_mo_257897.main := by
  have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ => rfl, ?_, ?_,
    no_zero_dirichlet_mode, ?_, ?_⟩
  · intro n
    refine ⟨continuousOn_const, ⟨Real.pi / 2, hmid, one_ne_zero⟩,
      ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩, ?_⟩
    intro x hx
    refine ⟨differentiableAt_const _, ?_⟩
    simpa only [one_mul, deriv_const, zero_mul, neg_zero] using
      (hasDerivAt_const x (0 : ℝ))
  · refine ⟨Real.continuous_sin.continuousOn, ⟨Real.pi / 2, hmid, ?_⟩,
      ⟨Real.sin_zero, Real.sin_pi⟩, ?_⟩
    · rw [Real.sin_pi_div_two]
      exact one_ne_zero
    · intro x hx
      refine ⟨Real.differentiable_sin x, ?_⟩
      simpa only [one_mul, Real.deriv_sin] using Real.hasDerivAt_cos x
  · rintro ⟨a, h⟩
    exact one_ne_zero h.2.2.1.1
  · rintro ⟨a, u, hu, hlim⟩
    have ha : a = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    exact no_zero_dirichlet_mode ⟨u, ha ▸ hu⟩
