import OMAStatements.S_mo_373689

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hper_df : Function.Periodic (deriv f) ℓ := fun t => by
    have hd : HasDerivAt (fun s => f (s + ℓ)) (deriv f (t + ℓ)) t := by
      have h1 := (hdiff (t + ℓ)).hasDerivAt.comp t ((hasDerivAt_id t).add_const ℓ)
      simpa [Function.comp_def] using h1
    have heq : (fun s => f (s + ℓ)) = f := funext hper
    rw [heq] at hd
    exact hd.deriv.symm
  let g : ℝ → ℝ := fun t => f t ^ 2 + deriv f t ^ 2
  have hcont_g : Continuous g := (hcont_f.pow 2).add (hcont_df.pow 2)
  have hper_g : Function.Periodic g ℓ := fun t => by
    simp only [g, hper t, hper_df t]
  have hint_g : ∫ t in x..(x + ℓ), g t = ∫ t in (0 : ℝ)..ℓ, g t := by
    simpa using hper_g.intervalIntegral_add_eq x 0
  have h_nonneg_g : ∀ t, 0 ≤ g t := fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint_g_nonneg : 0 ≤ ∫ t in (0 : ℝ)..ℓ, g t :=
    intervalIntegral.integral_nonneg hℓ.le (fun t _ => h_nonneg_g t)
  have h_pt : ∀ y ∈ Set.Icc x (x + ℓ),
      f x ^ 2 ≤ f y ^ 2 + (1 / 2 : ℝ) * ∫ t in x..(x + ℓ), g t := by
    intro y hy
    have hderiv : ∀ t, HasDerivAt (fun s => f s ^ 2) (2 * f t * deriv f t) t := by
      intro t
      have h1 := (hdiff t).hasDerivAt.pow 2
      change HasDerivAt (fun s => f s ^ 2) (2 * f t ^ (2 - 1) * deriv f t) t at h1
      convert h1 using 1
      ring
    have hcont_prod : Continuous (fun t => 2 * f t * deriv f t) :=
      (continuous_const.mul hcont_f).mul hcont_df
    have h_ftc1 : ∫ t in x..y, (2 * f t * deriv f t) = f y ^ 2 - f x ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont_prod.intervalIntegrable x y)
    have h_ftc2 : ∫ t in y..(x + ℓ), (2 * f t * deriv f t) = f (x + ℓ) ^ 2 - f y ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont_prod.intervalIntegrable y (x + ℓ))
    have hfx_eq : f (x + ℓ) = f x := hper x
    have h_diff_eq : 2 * (f x ^ 2 - f y ^ 2) =
        (∫ t in y..(x + ℓ), (2 * f t * deriv f t)) - ∫ t in x..y, (2 * f t * deriv f t) := by
      rw [h_ftc1, h_ftc2, hfx_eq]
      ring
    have h_abs_le : ∀ a b : ℝ, a ≤ b →
        |∫ t in a..b, (2 * f t * deriv f t)| ≤ ∫ t in a..b, g t := by
      intro a b hab
      calc |∫ t in a..b, (2 * f t * deriv f t)|
          ≤ ∫ t in a..b, |2 * f t * deriv f t| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ t in a..b, g t := by
            apply intervalIntegral.integral_mono_on hab
            · exact (hcont_prod.abs).intervalIntegrable a b
            · exact hcont_g.intervalIntegrable a b
            · intro t _
              simp only [g]
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              nlinarith [sq_nonneg (|f t| - |deriv f t|), sq_abs (f t), sq_abs (deriv f t)]
    have h1 := h_abs_le x y hy.1
    have h2 := h_abs_le y (x + ℓ) hy.2
    have h_adj : (∫ t in x..y, g t) + ∫ t in y..(x + ℓ), g t = ∫ t in x..(x + ℓ), g t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable x y) (hcont_g.intervalIntegrable y (x + ℓ))
    have h_bound : 2 * (f x ^ 2 - f y ^ 2) ≤ ∫ t in x..(x + ℓ), g t := by
      have h_le1 : -(∫ t in x..y, (2 * f t * deriv f t)) ≤ |∫ t in x..y, (2 * f t * deriv f t)| :=
        neg_le_abs _
      have h_le2 : (∫ t in y..(x + ℓ), (2 * f t * deriv f t)) ≤ |∫ t in y..(x + ℓ), (2 * f t * deriv f t)| :=
        le_abs_self _
      linarith
    linarith
  have h_int_le : ∫ y in x..(x + ℓ), f x ^ 2 ≤
      ∫ y in x..(x + ℓ), (f y ^ 2 + (1 / 2 : ℝ) * ∫ t in x..(x + ℓ), g t) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact continuous_const.intervalIntegrable x (x + ℓ)
    · exact ((hcont_f.pow 2).add continuous_const).intervalIntegrable x (x + ℓ)
    · intro y hy
      exact h_pt y hy
  have h_lhs : ∫ y in x..(x + ℓ), f x ^ 2 = ℓ * f x ^ 2 := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have h_rhs : ∫ y in x..(x + ℓ), (f y ^ 2 + (1 / 2 : ℝ) * ∫ t in x..(x + ℓ), g t) =
      (∫ y in x..(x + ℓ), f y ^ 2) + ℓ * ((1 / 2 : ℝ) * ∫ t in x..(x + ℓ), g t) := by
    have hf2 : Continuous (fun y => f y ^ 2) := hcont_f.pow 2
    rw [intervalIntegral.integral_add (hf2.intervalIntegrable x (x + ℓ))
      (continuous_const.intervalIntegrable x (x + ℓ))]
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h_f2_le_g : ∫ y in x..(x + ℓ), f y ^ 2 ≤ ∫ y in x..(x + ℓ), g y := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (hcont_f.pow 2).intervalIntegrable x (x + ℓ)
    · exact hcont_g.intervalIntegrable x (x + ℓ)
    · intro y _
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h_ell_mul : ℓ * f x ^ 2 ≤ (1 + ℓ / 2) * ∫ t in (0 : ℝ)..ℓ, g t := by
    rw [h_lhs, h_rhs, hint_g] at h_int_le
    rw [hint_g] at h_f2_le_g
    linarith
  have h_div : f x ^ 2 ≤ (1 / ℓ + 1 / 2) * ∫ t in (0 : ℝ)..ℓ, g t := by
    have h_inv : (1 / ℓ + 1 / 2) * ∫ t in (0 : ℝ)..ℓ, g t =
        ((1 + ℓ / 2) * ∫ t in (0 : ℝ)..ℓ, g t) / ℓ := by
      field_simp
    rw [h_inv, le_div_iff₀ hℓ]
    linarith
  have h_coeff : 1 / ℓ + 1 / 2 ≤ ℓ / 2 + 2 / ℓ := by
    rw [← sub_nonneg]
    have h_eq : ℓ / 2 + 2 / ℓ - (1 / ℓ + 1 / 2) = ((ℓ - 1 / 2) ^ 2 + 7 / 4) / (2 * ℓ) := by
      field_simp
      ring
    rw [h_eq]
    positivity
  calc f x ^ 2
      ≤ (1 / ℓ + 1 / 2) * ∫ t in (0 : ℝ)..ℓ, g t := h_div
    _ ≤ (ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, g t :=
        mul_le_mul_of_nonneg_right h_coeff hint_g_nonneg
    _ = (ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, (f t ^ 2 + deriv f t ^ 2) := rfl
