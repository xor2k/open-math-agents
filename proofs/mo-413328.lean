import OMAStatements.S_mo_413328

open OMA.S_mo_413328

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, mul_ne_zero (by norm_num) Real.pi_ne_zero⟩
  · intro t x y
    change
      (Real.cos (2 * Real.pi * t) * x - Real.sin (2 * Real.pi * t) * y) ^ 2 +
        (Real.sin (2 * Real.pi * t) * x + Real.cos (2 * Real.pi * t) * y) ^ 2 =
        x ^ 2 + y ^ 2
    calc
      _ = (Real.sin (2 * Real.pi * t) ^ 2 + Real.cos (2 * Real.pi * t) ^ 2) *
          (x ^ 2 + y ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
  · intro x y
    constructor
    · simp [flow]
    · simp [flow, Real.cos_two_pi, Real.sin_two_pi]
  · have hLinear :
        HasDerivAt (fun t : ℝ => (2 * Real.pi) * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    simpa [flow, Function.comp_def] using hLinear.sin
