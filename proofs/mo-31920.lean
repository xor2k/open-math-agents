import OMAStatements.S_mo_31920

open OMA.S_mo_31920

theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have velocity₀ : (fun s => deriv (fun u => latitude r h u 0) s) =
      fun s => r * -Real.sin s := by
    funext s
    exact ((Real.hasDerivAt_cos s).const_mul r).deriv
  have velocity₁ : (fun s => deriv (fun u => latitude r h u 1) s) =
      fun s => r * Real.cos s := by
    funext s
    exact ((Real.hasDerivAt_sin s).const_mul r).deriv
  have velocity₂ : (fun s => deriv (fun u => latitude r h u 2) s) =
      fun _ => 0 := by
    funext s
    exact deriv_const s h
  have acceleration₀ : deriv (fun s => r * -Real.sin s) t = -(r * Real.cos t) := by
    calc
      _ = r * -Real.cos t := ((Real.hasDerivAt_sin t).neg.const_mul r).deriv
      _ = _ := mul_neg _ _
  have acceleration₁ : deriv (fun s => r * Real.cos s) t = -(r * Real.sin t) := by
    simpa only [mul_neg] using ((Real.hasDerivAt_cos t).const_mul r).deriv
  have trig := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (r * Real.cos t)^2 + (r * Real.sin t)^2 + h^2 = 1
    linear_combination r^2 * trig + hh
  · simp only [latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · unfold sqNorm
    change (fun s => deriv (fun u => latitude r h u 0) s) t ^ 2 +
      (fun s => deriv (fun u => latitude r h u 1) s) t ^ 2 +
      (fun s => deriv (fun u => latitude r h u 2) s) t ^ 2 = r^2
    rw [velocity₀, velocity₁, velocity₂]
    linear_combination r^2 * trig
  · have radius : r^2 - 1 = -h^2 := by linarith
    have norm_acceleration : sqNorm (tangentAcceleration r h t) = r^2 * h^2 := by
      unfold sqNorm tangentAcceleration
      rw [velocity₀, velocity₁, velocity₂, acceleration₀, acceleration₁, deriv_const]
      change (-(r * Real.cos t) + r^2 * (r * Real.cos t))^2 +
        (-(r * Real.sin t) + r^2 * (r * Real.sin t))^2 + (0 + r^2 * h)^2 = r^2 * h^2
      calc
        _ = (r^2 - 1)^2 * r^2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + r^4 * h^2 := by ring
        _ = r^2 * h^2 := by
          rw [trig, radius]
          linear_combination r^2 * h^2 * hh
    rw [norm_acceleration]
    field_simp [hr.ne']
