import OMAStatements.S_mo_321849

open OMA.S_mo_321849

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  constructor
  · intro hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨p, hp⟩ := hx
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff 1) hp
    norm_num [Polynomial.coeff_X_pow_mul'] at hcoeff
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
