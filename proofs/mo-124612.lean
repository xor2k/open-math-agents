import OMAStatements.S_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _hb
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id t).const_mul (-b)).exp
    simpa [mul_comm] using h
  · intro ht
    rw [abs_of_pos (Real.exp_pos (-b * t)), Real.log_exp, mul_div_cancel_right₀ _ ht]
