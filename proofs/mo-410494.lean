import OMAStatements.S_mo_410494

open OMA.S_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  let a := 1 / (Real.cosh u)^2
  let r := a * Real.cosh u
  change 0 < a ∧ 0 < r ∧ r^2 + (r * Real.sinh u)^2 = 1 ∧
    r * Real.sinh u / r = Real.sinh u ∧
    HasDerivAt (fun x : ℝ => a * Real.cosh (x / a)) (Real.sinh u) (a * u)
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have ha : 0 < a := one_div_pos.mpr (pow_pos hc 2)
  have hr : 0 < r := mul_pos ha hc
  have hrc : r * Real.cosh u = 1 := by
    dsimp [r, a]
    field_simp [hc.ne']
  have hcosh : (Real.cosh u)^2 = 1 + (Real.sinh u)^2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · calc
      r^2 + (r * Real.sinh u)^2 = r^2 * (1 + (Real.sinh u)^2) := by ring
      _ = (r * Real.cosh u)^2 := by rw [← hcosh]; ring
      _ = 1 := by rw [hrc]; norm_num
  · exact mul_div_cancel_left₀ (Real.sinh u) hr.ne'
  · have hx : (a * u) / a = u := mul_div_cancel_left₀ u ha.ne'
    have hder : a * (Real.sinh ((a * u) / a) * (1 / a)) = Real.sinh u := by
      rw [hx]
      field_simp [ha.ne']
    simpa only [id_eq, hder] using
      (((hasDerivAt_id (a * u)).div_const a).cosh.const_mul a)
