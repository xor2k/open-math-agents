import OMAStatements.S_mo_426083

/-!
Source: https://mathoverflow.net/questions/426083
Credit: @Kay0k1

Exact phase condition for purely imaginary complex numbers and rational bracket for
(14.134725 - 4*pi) / (pi/2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_426083.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r θ hr
    have hre : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    rw [hre, mul_eq_zero, or_iff_right hr.ne']
    rw [Real.cos_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  · intro r θ hr
    have hre : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him, mul_eq_zero, or_iff_right hr.ne', mul_pos_iff_of_pos_left hr]
    constructor
    · rintro ⟨hcos, hsin⟩
      rw [Real.cos_eq_zero_iff] at hcos
      obtain ⟨m, hm⟩ := hcos
      rw [hm] at hsin
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨k, ?_⟩
        push_cast at hm
        linarith
      · exfalso
        have hsin' : Real.sin ((2 * (k : ℝ) + 1) * Real.pi + Real.pi / 2) = -1 := by
          rw [show (2 * (k : ℝ) + 1) * Real.pi + Real.pi / 2 =
            (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi) by ring]
          rw [Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
        push_cast at hsin
        rw [show (2 * (2 * (k : ℝ) + 1) + 1) * Real.pi / 2 =
            (2 * (k : ℝ) + 1) * Real.pi + Real.pi / 2 by ring] at hsin
        linarith
    · rintro ⟨k, rfl⟩
      constructor
      · rw [Real.cos_eq_zero_iff]
        exact ⟨2 * k, by push_cast; ring⟩
      · rw [show Real.pi / 2 + 2 * (k : ℝ) * Real.pi = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring]
        rw [Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
        norm_num
  · have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
    have hpi_pos : 0 < Real.pi / 2 := by positivity
    rw [lt_div_iff₀ hpi_pos]
    linarith
  · have hpi_lo : 3.141592 < Real.pi := Real.pi_gt_d6
    have hpi_pos : 0 < Real.pi / 2 := by positivity
    rw [div_lt_iff₀ hpi_pos]
    linarith
