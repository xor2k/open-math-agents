import OMAStatements.S_mo_150125

open OMA.S_mo_150125

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.smul contDiff_id
  · exact contDiff_const.smul contDiff_id
  · intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨by linarith, by linarith⟩
  · intro x
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  · intro x
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  · intro x
    exact O.toLinearEquiv.map_smul (2 : ℝ) x
