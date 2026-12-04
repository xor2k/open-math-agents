import OMAStatements.S_mo_282557

open OMA.S_mo_282557

theorem OMA.solution : type_of% @OMA.S_mo_282557.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro u t ht x
    simp only [sol, neg_mul, one_mul, mul_zero, zero_mul,
      intervalIntegral.integral_zero, add_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm u _) (Real.exp_pos _).le
  · intro T hT h
    obtain ⟨f, hf⟩ := h (1 : State) 1 zero_lt_one
    have hh := hf 0
    simpa [sol] using hh
  · intro T hT h
    obtain ⟨f, hf⟩ := h (1 : State)
    have hh := hf 0
    simpa [sol] using hh
  · intro T hT u v
    let shift : ℝ × X → X := fun p => p.2 + ((T - p.1 : ℝ) : X)
    have hs : Continuous shift := by
      dsimp [shift]
      fun_prop
    let f : Input :=
      ⟨fun p => (v (shift p) - u (shift p - (T : X))) / T,
        ((v.continuous.comp hs).sub (u.continuous.comp (hs.sub continuous_const))).div_const T⟩
    refine ⟨f, ?_⟩
    intro x
    have he (s : ℝ) : f (s, x - ((T - s : ℝ) : X)) =
        (v x - u (x - (T : X))) / T := by
      change (v (x - ((T - s : ℝ) : X) + ((T - s : ℝ) : X)) -
        u (x - ((T - s : ℝ) : X) + ((T - s : ℝ) : X) - (T : X))) / T = _
      rw [sub_add_cancel]
    simp only [sol, zero_mul, Real.exp_zero, one_mul, he,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ne_of_gt hT]
    <;> ring
  · intro h
    have hh := h (1 : State)
    have h₁ : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 0) := by
      simpa [sol] using hh
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₁)
