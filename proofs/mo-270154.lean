import OMAStatements.S_mo_270154

theorem OMA.solution : type_of% @OMA.S_mo_270154.main := by
  intro H _ _ D S a
  constructor
  · rw [add_mul, mul_add, add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    calc
      ‖S * a - a * S‖ ≤ ‖S * a‖ + ‖a * S‖ := norm_sub_le _ _
      _ ≤ ‖S‖ * ‖a‖ + ‖a‖ * ‖S‖ :=
        add_le_add (S.opNorm_comp_le a) (a.opNorm_comp_le S)
      _ = 2 * ‖S‖ * ‖a‖ := by rw [mul_comm ‖a‖, two_mul, add_mul]
  · intro hD hS t x y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hD, hS]
