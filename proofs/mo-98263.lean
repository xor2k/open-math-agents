import OMAStatements.S_mo_98263

open MeasureTheory
open scoped FourierTransform

/-- The Fourier kernel has unit modulus.
adapted from `norm_fourier_le` in proofs/mo-78067.lean -/
private theorem fourier_norm_bound (g : ℝ → ℂ) (x : ℝ) :
    ‖𝓕 g x‖ ≤ ∫ t, ‖g t‖ := by
  rw [Real.fourier_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])

/-- An integrable derivative gives a bound that decays inversely with frequency.
adapted from `norm_fourier_le_integral_deriv_div` in proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R3.H1.lean -/
private theorem fourier_decay (f : ℝ → ℂ) (hf : Integrable f) (hdiff : Differentiable ℝ f)
    (hderiv : Integrable (deriv f)) {y : ℝ} (hy : y ≠ 0) :
    ‖𝓕 f y‖ ≤ (∫ x, ‖deriv f x‖) / (2 * Real.pi * |y|) := by
  have hbound := fourier_norm_bound (deriv f) y
  rw [congrFun (Real.fourier_deriv hf hdiff hderiv) y] at hbound
  simp only [norm_smul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le] at hbound
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm ‖𝓕 f y‖] using hbound)

/-- The first absolute moment bounds the derivative of the Fourier transform. -/
private theorem fourier_derivative_bound {f : ℝ → ℂ} (hf : Integrable f)
    (hmoment : Integrable (fun x : ℝ => x • f x)) (y : ℝ) :
    ‖deriv (𝓕 f) y‖ ≤ 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖ := by
  rw [Real.deriv_fourier hf hmoment]
  refine (fourier_norm_bound _ y).trans_eq ?_
  have hsmul (x : ℝ) :
      (-2 * ↑Real.pi * Complex.I * (x : ℂ)) • f x =
        (-2 * ↑Real.pi * Complex.I) • (x • f x) := by
    rw [mul_smul, Complex.coe_smul]
  simp_rw [hsmul, norm_smul (-2 * ↑Real.pi * Complex.I : ℂ), norm_mul, norm_neg,
    Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le, integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hdiff hderiv hmoment R δ M samples hR hnet hsamples y
  by_cases hy : |y| ≤ R
  · obtain ⟨s, hs, hys⟩ := hnet y hy
    apply le_trans _ (le_max_left _ _)
    have hdiffFourier (x : ℝ) : DifferentiableAt ℝ (𝓕 f) x :=
      (Real.hasDerivAt_fourier hf hmoment x).differentiableAt
    have hclose : ‖𝓕 f y - 𝓕 f s‖ ≤ (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * |y - s| := by
      simpa only [Real.norm_eq_abs] using
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun x _ => hdiffFourier x) (fun x _ => fourier_derivative_bound hf hmoment x)
          (Set.mem_univ s) (Set.mem_univ y)
    calc
      ‖𝓕 f y‖ ≤ ‖𝓕 f s‖ + ‖𝓕 f y - 𝓕 f s‖ := by
        rw [norm_sub_rev (𝓕 f y) (𝓕 f s)]
        exact norm_le_insert _ _
      _ ≤ _ := add_le_add (hsamples s hs)
        (hclose.trans (mul_le_mul_of_nonneg_left hys (by positivity)))
  · apply le_trans _ (le_max_right _ _)
    have hRy : R < |y| := lt_of_not_ge hy
    have hy₀ : y ≠ 0 := abs_pos.mp (hR.trans hRy)
    refine (fourier_decay f hf hdiff hderiv hy₀).trans ?_
    exact div_le_div_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hRy.le (by positivity))
