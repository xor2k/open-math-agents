import OMAStatements.S_mo_271888

open OMA.S_mo_271888
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_271888.main := by
  intro γ hγ hne
  let f : ℝ → ℂ := fun t => deriv γ t / γ t
  let P : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, f t
  change ∃ k : ℤ,
    P 1 = Complex.log (γ 1 / γ 0) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ∧
    (‖γ 1 / γ 0 - 1‖ ≤ 1 / 2 →
      ‖P 1 - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ ≤
        (3 / 2) * ‖γ 1 / γ 0 - 1‖)
  have hc : ContinuousOn f (Icc 0 1) :=
    (hγ.continuous_deriv le_rfl).continuousOn.div hγ.continuous.continuousOn hne
  have hm : StronglyMeasurable f :=
    (hγ.continuous_deriv le_rfl).measurable.div hγ.continuous.measurable |>.stronglyMeasurable
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hdP (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt P (f u) (Icc 0 1) u := by
    have hi : IntervalIntegrable f volume 0 u := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact hc.mono (Icc_subset_Icc_right hu.2)
    have hcu : ContinuousAt f u :=
      (hγ.continuous_deriv le_rfl).continuousAt.div hγ.continuous.continuousAt (hne u hu)
    exact (intervalIntegral.integral_hasDerivAt_right hi
      hm.stronglyMeasurableAtFilter hcu).hasDerivWithinAt
  let F : ℝ → ℂ := fun u => Complex.exp (-P u) * γ u
  have hdF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt F 0 (Icc 0 1) u := by
    have hdγ := ((hγ.differentiable one_ne_zero u).hasDerivAt).hasDerivWithinAt (s := Icc 0 1)
    have hz : Complex.exp (-P u) * (-f u) * γ u +
        Complex.exp (-P u) * deriv γ u = 0 := by
      dsimp only [f]
      field_simp [hne u hu]
      ring
    rw [← hz]
    exact (hdP u hu).neg.cexp.mul hdγ
  have hconst : F 1 = F 0 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := fun _ => 0) (C := 0)
      hdF (by simp) (convex_Icc 0 1) h0 h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
  have heq : Complex.exp (-P 1) * γ 1 = γ 0 := by
    simpa [F, show P 0 = 0 by simp [P]] using hconst
  have hexp : Complex.exp (P 1) = γ 1 / γ 0 := by
    calc
      Complex.exp (P 1) = Complex.exp (P 1) * γ 0 / γ 0 := by
        rw [mul_div_cancel_right₀ _ (hne 0 h0)]
      _ = γ 1 / γ 0 := by
        rw [← heq, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  let r := γ 1 / γ 0
  have hr : r ≠ 0 := div_ne_zero (hne 1 h1) (hne 0 h0)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (hexp.trans (Complex.exp_log hr).symm)
  refine ⟨k, hk, ?_⟩
  change ‖r - 1‖ ≤ 1 / 2 →
    ‖P 1 - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ ≤ (3 / 2) * ‖r - 1‖
  intro hb
  rw [hk, add_sub_cancel_right]
  let a := ‖r - 1‖
  have ha : 0 ≤ a := norm_nonneg _
  have hab : a ≤ 1 / 2 := hb
  have halt : a < 1 := by linarith
  have hlog := Complex.norm_log_one_add_le (z := r - 1) halt
  rw [show 1 + (r - 1) = r by ring] at hlog
  change ‖Complex.log r‖ ≤ a ^ 2 * (1 - a)⁻¹ / 2 + a at hlog
  change ‖Complex.log r‖ ≤ (3 / 2) * a
  have hfrac : a ^ 2 / (1 - a) ≤ a := by
    apply (div_le_iff₀ (sub_pos.mpr halt)).2
    nlinarith [mul_nonneg ha (show 0 ≤ 1 - 2 * a by linarith)]
  rw [← div_eq_mul_inv] at hlog
  linarith
