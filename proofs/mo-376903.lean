import OMAStatements.S_mo_376903

theorem OMA.solution : type_of% @OMA.S_mo_376903.main := by
  refine ⟨Real.exp, Real.contDiff_exp, ?_, ?_, ?_⟩
  · intro x
    rw [Real.deriv_exp]
    exact (Real.exp_pos x).ne'
  · rintro ⟨x, hx⟩
    exact (Real.exp_pos x).ne' hx
  · intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    have hzero : Real.exp (Real.log δ) - δ = 0 := sub_eq_zero.mpr (Real.exp_log hδ)
    refine ⟨fun x => Real.exp x - δ, Real.contDiff_exp.sub contDiff_const,
      ?_, ?_, ⟨Real.log δ, hzero⟩, ?_⟩
    · intro x
      rw [((Real.hasDerivAt_exp x).sub_const δ).deriv]
      exact (Real.exp_pos x).ne'
    · refine ⟨δ, hδ, half_lt_self hε, ?_⟩
      intro x
      rw [Real.dist_eq, sub_sub_cancel, abs_of_pos hδ]
    · rintro ⟨e⟩
      obtain ⟨x, hx⟩ := e.symm ⟨Real.log δ, hzero⟩
      exact (Real.exp_pos x).ne' hx
