import OMAStatements.S_mo_421011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421011.main) := by
  intro h
  let ψ : ℝ → ℝ := fun k => Real.exp (-(1 : ℝ) * k ^ 2)
  let f : ℝ → ℝ := fun x => Real.sqrt Real.pi * Real.exp (-x ^ 2 / 4)
  have hψ_pos : ∀ k, 0 < ψ k := fun k => Real.exp_pos _
  have hψ_int : MeasureTheory.Integrable ψ := integrable_exp_neg_mul_sq zero_lt_one
  have hf : ∀ x, (f x : ℂ) = ∫ k : ℝ,
      (ψ k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    intro x
    have hfg := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (t := (x : ℂ))
    have h_eq : (fun k : ℝ => (ψ k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
        (fun k : ℝ => Complex.exp (Complex.I * (x : ℂ) * (k : ℂ)) *
          Complex.exp (-(1 : ℂ) * (k : ℂ) ^ 2)) := by
      ext k
      simp only [ψ, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_one, Complex.ofReal_pow]
      ring_nf
    rw [h_eq, hfg]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    congr 1
    · rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      norm_num
    · ring_nf
  obtain ⟨x₀, hx₀⟩ := h ψ f hψ_pos hψ_int hf
  have hlt : f (|x₀| + 1) < f x₀ := by
    dsimp [f]
    refine mul_lt_mul_of_pos_left (Real.exp_strictMono ?_) (Real.sqrt_pos.mpr Real.pi_pos)
    have hsq : x₀ ^ 2 < (|x₀| + 1) ^ 2 := by
      have : 0 ≤ |x₀| := abs_nonneg x₀
      nlinarith [sq_abs x₀]
    linarith
  exact absurd (hx₀ (|x₀| + 1)) (not_le_of_gt hlt)
