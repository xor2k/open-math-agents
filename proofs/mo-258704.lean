import OMAStatements.S_mo_258704

open MeasureTheory OMA.S_mo_258704
open scoped FourierTransform SchwartzMap RealInnerProductSpace

private theorem phase_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ ‖a - b‖ := by
  have h :
      Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) *
          Complex.exp ((b : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem schwartz_sub_le_moment {n : ℕ} (g : 𝓢(E n, ℂ)) (x y : E n) :
    ‖g x - g y‖ ≤ (2 * Real.pi * ‖x - y‖) * moment g := by
  let χ (z w : E n) : ℂ := Complex.exp ((↑(2 * Real.pi * ⟪w, z⟫) : ℂ) * Complex.I)
  let G : 𝓢(E n, ℂ) := 𝓕 g
  have hχ (z : E n) : Integrable (fun w => χ z w * G w) := by
    refine G.integrable.mono ?_ (Filter.Eventually.of_forall fun w => ?_)
    · have hcont : Continuous (fun w => χ z w * G w) := by
        unfold χ
        fun_prop
      exact hcont.aestronglyMeasurable
    · simp only [χ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hinv (z : E n) : g z = ∫ w, χ z w * G w := by
    calc
      g z = (𝓕⁻ G : 𝓢(E n, ℂ)) z := by
        rw [show G = 𝓕 g from rfl, FourierTransform.fourierInv_fourier_eq]
      _ = ∫ w, χ z w * G w := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        simp only [χ, smul_eq_mul]
  have hmoment : Integrable (fun w : E n => ‖w‖ * ‖G w‖) := by
    simpa only [pow_one] using G.integrable_pow_mul volume 1
  have hphase (w : E n) : ‖χ x w - χ y w‖ ≤ (2 * Real.pi * ‖x - y‖) * ‖w‖ := by
    calc
      ‖χ x w - χ y w‖ ≤ ‖2 * Real.pi * ⟪w, x⟫ - 2 * Real.pi * ⟪w, y⟫‖ :=
        phase_sub_le _ _
      _ = 2 * Real.pi * |⟪w, x - y⟫| := by
        rw [Real.norm_eq_abs, ← mul_sub, ← inner_sub_right, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      _ ≤ 2 * Real.pi * (‖w‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ = (2 * Real.pi * ‖x - y‖) * ‖w‖ := by ring
  rw [hinv x, hinv y, ← integral_sub (hχ x) (hχ y), moment, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hmoment.const_mul _) (Filter.Eventually.of_forall fun w => ?_)
  rw [← sub_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hphase w) (norm_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_258704.main := by
  rintro n B f ⟨g₀, hg₀⟩ x hx y hy hxy
  refine le_csInf ⟨moment g₀, g₀, hg₀, rfl⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  have hdenom : 0 < 2 * Real.pi * ‖x - y‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  apply (div_le_iff₀ hdenom).mpr
  have h := schwartz_sub_le_moment g x y
  rw [hg.2 x hx, hg.2 y hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  rwa [mul_comm (moment g)]
