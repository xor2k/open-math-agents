import OMAStatements.S_mo_366629
open OMA.S_mo_366629

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, x u
  have hF (s : ℝ) : HasDerivAt F (x s) s := by
    exact intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 s)
      hx.stronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
  have hsub (s : ℝ) : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
    change HasDerivAt ((fun _ : ℝ => t) - id) (-1) s
    simpa using (hasDerivAt_const s t).sub (hasDerivAt_id s)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ => t - s) (v := F) (u' := fun _ => (-1 : ℝ)) (v' := x)
    (a := 0) (b := t) (fun s _ => hsub s) (fun s _ => hF s)
    (continuous_const.intervalIntegrable 0 t) (hx.intervalIntegrable 0 t)
  simpa [F] using hparts
