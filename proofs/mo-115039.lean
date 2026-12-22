import OMAStatements.S_mo_115039
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  intro m hm ⟨u, hu⟩
  have h0 := congrArg (coeff (m * 0)) hu
  have h1 := congrArg (coeff (m * 1)) hu
  have h2 := congrArg (coeff (m + 1)) hu
  rw [coeff_expand_mul] at h0 h1
  rw [coeff_expand_of_not_dvd] at h2
  · rw [mul_one] at h1
    rw [mul_zero] at h0
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
    rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at h2
    rw [coeff_X_pow_mul', if_neg (by omega)] at h0
    simp at h1 h2
    rw [coeff_zero_eq_constantCoeff_apply] at h0
    rw [h0] at h1
    linarith
  · intro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
