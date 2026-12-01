import OMAStatements.S_mo_12900

/-- The squared distance to the target has an interior critical point between the two visits
of the curve to the double point. -/
theorem OMA.solution : type_of% @OMA.S_mo_12900.main := by
  intro E _ _ _ f hf _ a b hab hloop y
  let g : ℝ → ℝ := fun t => ‖y - f t‖ ^ 2
  have hcont : Continuous g := (continuous_const.sub hf.continuous).norm.pow 2
  have hend : g a = g b := by simp only [g, hloop]
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg (t : ℝ) : HasDerivAt g (-(2 * inner ℝ (y - f t) (deriv f t))) t := by
    simpa only [inner_neg_right, mul_neg] using
      (((hdiff t).hasDerivAt.const_sub y).norm_sq)
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero hab hcont.continuousOn hend (fun t _ => hg t)
  have hn : inner ℝ (y - f t) (deriv f t) = 0 := by
    exact (mul_eq_zero.mp (neg_eq_zero.mp ht)).resolve_left (by norm_num)
  refine ⟨⟨(t, y - f t), hn⟩, ?_⟩
  change f t + (y - f t) = y
  rw [add_comm, sub_add_cancel]
