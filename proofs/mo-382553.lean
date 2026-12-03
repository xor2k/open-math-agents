import OMAStatements.S_mo_382553

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  refine ⟨Metric.mem_ball_self hr, (r : ℂ), (-r : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : r = -r := by exact_mod_cast h
    linarith
  · simp [abs_of_pos hr]
  · simp [abs_of_pos hr]
  · intro u hu
    rw [Metric.mem_sphere, dist_comm] at hu
    rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hu]
  · intro u hu
    rw [Metric.mem_sphere, dist_comm] at hu
    rw [dist_zero_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hu]
