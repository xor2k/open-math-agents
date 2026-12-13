import OMAStatements.S_mo_289796

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_289796.main := by
  intro M _ μ _ f e K_g hμ _hKg hf hf2 h_int
  dsimp only
  set A : ℝ := (μ Set.univ).toReal
  set c : ℝ := 2 * Real.pi * (e : ℝ) / A
  have hA : 0 < A := ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)
  have hcA : c * A = 2 * Real.pi * (e : ℝ) := div_mul_cancel₀ _ hA.ne'
  have h_eq : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by
    funext x
    ring
  have hdiff : Integrable (fun x => f x ^ 2 - 2 * c * f x) μ :=
    hf2.sub (hf.const_mul (2 * c))
  have h_sub_sq : Integrable (fun x => (f x - c) ^ 2) μ := by
    rw [h_eq]
    exact hdiff.add (integrable_const (c ^ 2))
  have h_int_sq : ∫ x, (f x - c) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) - (2 * Real.pi * (e : ℝ)) ^ 2 / A := by
    rw [h_eq, integral_add hdiff (integrable_const (c ^ 2)),
      integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul,
      integral_const, smul_eq_mul, measureReal_def, h_int]
    change (∫ x, f x ^ 2 ∂μ) - 2 * c * (2 * Real.pi * (e : ℝ)) + A * c ^ 2 =
      (∫ x, f x ^ 2 ∂μ) - (2 * Real.pi * (e : ℝ)) ^ 2 / A
    rw [← hcA]
    field_simp [hA.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_nonneg, ← h_int_sq]
    exact integral_nonneg (fun x => sq_nonneg (f x - c))
  · rw [← sub_eq_zero, ← h_int_sq,
      integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x - c)) h_sub_sq]
    simp only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero]
  · intro h_gb
    have hpi : 0 < 2 * Real.pi := by positivity
    have h_abs_c : |c| * A = 2 * Real.pi * |(e : ℝ)| := by
      rw [← abs_of_pos hA, ← abs_mul, hcA, abs_mul, abs_of_pos hpi]
    calc
      |c| = K_g ↔ |c| * A = K_g * A := (mul_left_inj' hA.ne').symm
      _ ↔ 2 * Real.pi * |(e : ℝ)| = 4 * Real.pi := by rw [h_abs_c, h_gb]
      _ ↔ |(e : ℝ)| = 2 := by
        rw [show 4 * Real.pi = 2 * Real.pi * 2 by ring, mul_right_inj' hpi.ne']
      _ ↔ (e : ℝ) = 2 ∨ (e : ℝ) = -2 := abs_eq (by positivity)
      _ ↔ e = 2 ∨ e = -2 := by norm_cast
