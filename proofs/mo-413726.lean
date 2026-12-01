import OMAStatements.S_mo_413726

open OMA.S_mo_413726

/-- The mixed plane spanned by the horizontal lift of `e` and the angular vertical field
realizes the mixed Sasaki curvature formula of Gudmundsson and Kappos,
*On the geometry of tangent bundles*, Proposition 7.7(ii). -/
private theorem sectional_zero_two (r : ℝ) (hr : 0 < r) :
    sectional r 0 2 = r ^ 2 / 4 := by
  simp [sectional, Fin.sum_univ_four, Gamma, D, metric, weight, bracket,
    Fin.ext_iff, Nat.reduceMod, -Fin.val_eq_zero_iff]
  field_simp [hr.ne']
  ring

theorem OMA.solution : type_of% @OMA.S_mo_413726.main := by
  rintro ⟨C, hC⟩
  have hr : 0 < 2 * (|C| + 1) := by positivity
  have h := hC _ hr 0 2 (by decide)
  rw [sectional_zero_two _ hr] at h
  nlinarith [sq_nonneg |C|, abs_nonneg C, le_abs_self C]
