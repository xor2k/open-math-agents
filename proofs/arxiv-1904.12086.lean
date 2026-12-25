import OMAStatements.S_arxiv_1904_12086

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12086.main := by
  intro p q θ ρ lam hp _hp₁ _hρ _hlam hdecay f
  set a : ℝ := q * ρ ^ θ / 2 - 2 * lam with ha_def
  have ha : 0 < a := by linarith
  have hf_eq : ∀ t : ℝ, f t = t ^ (p - 1) * Real.exp (-a * t ^ p) := by
    intro t
    change t ^ (p - 1) * Real.exp (2 * lam * t ^ p - q / 2 * ρ ^ θ * t ^ p) = _
    congr 2
    rw [ha_def]
    ring
  refine ⟨1 / (a * p), by positivity, fun T hT => ?_⟩
  have hint : IntervalIntegrable f volume 0 T := by
    have hpow : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hpow.mono_fun ?_ ?_
    · exact (((measurable_id.pow_const (p - 1)).mul
        (((measurable_id.pow_const p).const_mul (2 * lam)).sub
          ((measurable_id.pow_const p).const_mul (q / 2 * ρ ^ θ))).exp).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hT.le] at ht
      have ht0 : 0 ≤ t := ht.1.le
      rw [hf_eq t, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_nonneg _)),
        abs_of_nonneg (Real.rpow_nonneg ht0 _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
          (Real.rpow_nonneg ht0 _)))
  refine ⟨hint, ?_⟩
  let F : ℝ → ℝ := fun t => -(1 / (a * p)) * Real.exp (-a * t ^ p)
  have hcont : ContinuousOn F (Icc 0 T) := by
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
    exact continuousOn_const.mul (Continuous.continuousOn (Real.continuous_rpow_const hp.le))
  have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt F (f t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have h2 : HasDerivAt (fun x : ℝ => -a * x ^ p) (-a * (p * t ^ (p - 1))) t :=
      h1.const_mul (-a)
    have h3 : HasDerivAt F (-(1 / (a * p)) * (Real.exp (-a * t ^ p) * (-a * (p * t ^ (p - 1))))) t :=
      (h2.exp).const_mul (-(1 / (a * p)))
    convert h3 using 1
    rw [hf_eq t]
    have ha0 : a ≠ 0 := ha.ne'
    have hp0 : p ≠ 0 := hp.ne'
    field_simp
  have hFTC : ∫ t in (0 : ℝ)..T, f t = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont hderiv hint
  rw [hFTC]
  have h0 : F 0 = -(1 / (a * p)) := by
    simp [F, Real.zero_rpow hp.ne']
  rw [h0]
  have hT_neg : F T ≤ 0 := by
    simp only [F]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_nonneg _)
  linarith
