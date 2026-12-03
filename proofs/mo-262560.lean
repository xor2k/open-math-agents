import OMAStatements.S_mo_262560

open OMA.S_mo_262560

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have exp_arg (z : ℂ) (hz : ‖z‖ = 1) :
      Complex.exp (Complex.ofReal (Complex.arg z) * Complex.I) = z := by
    simpa only [hz, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I z
  refine ⟨fun t : ℝ =>
    Complex.exp
      (Complex.ofReal ((1 - t) * Complex.arg A + t * Complex.arg B) * Complex.I),
    ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simpa only [sub_zero, one_mul, zero_mul, add_zero] using exp_arg A hA
  · simpa only [sub_self, zero_mul, one_mul, zero_add] using exp_arg B hB
  · intro t
    exact Complex.norm_exp_ofReal_mul_I _
