import OMAStatements.S_mo_421011

open OMA.S_mo_421011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421011.main) := by
  intro h
  have hπ : 0 < (Real.pi : ℂ).re := by
    simpa only [Complex.ofReal_re] using Real.pi_pos
  have hπ_ne : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hFourier (x : ℝ) :
      (Real.exp (-(x ^ 2) / (4 * Real.pi)) : ℂ) =
        ∫ k : ℝ, (Real.exp (-Real.pi * k ^ 2) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    calc
      _ = Complex.exp (-(x : ℂ) ^ 2 / (4 * (Real.pi : ℂ))) := by
        simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
          Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
      _ = ∫ k : ℝ, Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2) := by
        symm
        simpa only [div_self hπ_ne, Complex.one_cpow, one_mul] using
          (fourierIntegral_gaussian hπ (x : ℂ))
      _ = _ := by
        apply MeasureTheory.integral_congr_ae
        refine Filter.Eventually.of_forall ?_
        intro k
        have hPhase : Complex.I * (x : ℂ) * (k : ℂ) =
            Complex.I * (k : ℂ) * (x : ℂ) := by
          ac_rfl
        simp only [hPhase, Complex.ofReal_exp, Complex.ofReal_mul,
          Complex.ofReal_neg, Complex.ofReal_pow]
        exact mul_comm _ _
  obtain ⟨x₀, hx₀⟩ :=
    h (fun k => Real.exp (-Real.pi * k ^ 2))
      (fun x => Real.exp (-(x ^ 2) / (4 * Real.pi)))
      (fun k => Real.exp_pos _) (integrable_exp_neg_mul_sq Real.pi_pos) hFourier
  have hSquare : x₀ ^ 2 < (x₀ ^ 2 + 1) ^ 2 := by
    nlinarith [sq_nonneg x₀, sq_nonneg (x₀ ^ 2)]
  have hDenom : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hSmaller :
      Real.exp (-((x₀ ^ 2 + 1) ^ 2) / (4 * Real.pi)) <
        Real.exp (-(x₀ ^ 2) / (4 * Real.pi)) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hSquare) hDenom)
  exact (not_lt_of_ge (hx₀ (x₀ ^ 2 + 1))) hSmaller
