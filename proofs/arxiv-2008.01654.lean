import OMAStatements.S_arxiv_2008_01654

open Set MeasureTheory

private theorem spikeIntegral_eq_gamma_sq (d : ℝ) (hd : 0 < d) :
    (∫ u in Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 2) := by
  have hsum : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
  have hexp : (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (1 / 2 : ℂ)) (t := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  rw [hsum, Complex.Gamma_one, one_mul] at hbeta
  have hscaled := Complex.betaIntegral_scaled (1 / 2) (1 / 2) hd
  rw [hsum, sub_self, Complex.cpow_zero, one_mul, hexp] at hscaled
  rw [intervalIntegral.integral_of_le hd.le, integral_Ioc_eq_integral_Ioo] at hscaled
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, ← Complex.Gamma_ofReal, hhalf]
  rw [hbeta, ← hscaled, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le), Complex.ofReal_sub]

private theorem halfSpikeIntegral_eq (d : ℝ) :
    OMA.S_arxiv_2008_01654.halfSpikeIntegral d =
      if 0 < d then Real.sqrt Real.pi else 0 := by
  unfold OMA.S_arxiv_2008_01654.halfSpikeIntegral
  by_cases hd : 0 < d
  · rw [if_pos hd, spikeIntegral_eq_gamma_sq d hd]
    have hgamma : Real.Gamma (1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [mul_div_cancel_right₀ _ hgamma, Real.Gamma_one_half_eq]
  · rw [if_neg hd, Ioo_eq_empty hd]
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  intro c x t
  simp [halfSpikeIntegral_eq, sub_pos]
