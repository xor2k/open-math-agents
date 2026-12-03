import OMAStatements.S_mo_260021

open OMA.S_mo_260021

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have h :
      (fun x : ℝ => Real.exp (-g * x^2 + 2 * a * x)) =
        (fun x : ℝ => Real.exp (a^2 / g) * Real.exp (-g * (x - a / g)^2)) := by
    funext x
    have hexponent : -g * x^2 + 2 * a * x = a^2 / g + -g * (x - a / g)^2 := by
      field_simp [hg_ne] <;> ring
    simp only [hexponent, Real.exp_add]
  rw [h, intervalIntegral.integral_const_mul]
