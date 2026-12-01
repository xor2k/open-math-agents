import OMAStatements.S_mo_483610

/-- The quadratic derivative formula, adapted from `quadratic_deriv` in DeGiorgi.DeGiorgi_two.R1.H1.lean. -/
private theorem quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

/-- Substituting the cubic and its derivative verifies the delay equation. -/
theorem OMA.solution : type_of% @OMA.S_mo_483610.main := by
  intro C c₁ c₂ c₃ f hf
  refine ⟨by simp [hf 0], ?_⟩
  have hf' : f = fun t => c₃ * t ^ 3 + (C + c₁ * t + c₂ * t ^ 2) := by
    funext t
    rw [hf t]
    ring
  have hderiv (t : ℝ) : deriv f t = c₃ * (3 * t ^ 2) + (c₁ + 2 * c₂ * t) := by
    rw [hf']
    simpa using (((hasDerivAt_pow 3 t).const_mul c₃).fun_add (quadratic_deriv C c₁ c₂ t)).deriv
  intro x
  rw [hderiv x, hderiv (x / 2), hf x, hf (x / 2)]
  ring
