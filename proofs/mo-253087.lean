import OMAStatements.S_mo_253087

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (Real.sin t * Real.cos θ) ^ 2 + (Real.sin t * Real.sin θ) ^ 2 + (Real.cos t) ^ 2
        = (Real.sin t) ^ 2 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) + (Real.cos t) ^ 2 := by ring
      _ = (Real.sin t) ^ 2 * 1 + (Real.cos t) ^ 2 := by rw [Real.sin_sq_add_cos_sq]
      _ = (Real.sin t) ^ 2 + (Real.cos t) ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq t
  · simp
  · simp
  · have h1 : (fun u => deriv (fun s => Real.sin s * Real.cos θ) u) =
        fun u => Real.cos u * Real.cos θ := by
      ext u
      exact ((Real.hasDerivAt_sin u).mul_const (Real.cos θ)).deriv
    rw [h1, ((Real.hasDerivAt_cos t).mul_const (Real.cos θ)).deriv]
    ring
  · have h1 : (fun u => deriv (fun s => Real.sin s * Real.sin θ) u) =
        fun u => Real.cos u * Real.sin θ := by
      ext u
      exact ((Real.hasDerivAt_sin u).mul_const (Real.sin θ)).deriv
    rw [h1, ((Real.hasDerivAt_cos t).mul_const (Real.sin θ)).deriv]
    ring
  · have h1 : (fun u => deriv Real.cos u) = fun u => -Real.sin u := by
      ext u
      exact (Real.hasDerivAt_cos u).deriv
    rw [h1]
    exact (Real.hasDerivAt_sin t).neg.deriv
