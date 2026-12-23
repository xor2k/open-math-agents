import OMAStatements.S_mo_29099

open OMA.S_mo_29099 Real MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_29099.main := by
  constructor
  · rintro ⟨f, g, hf, hg, hc⟩
    have hdiv : (fun p => fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1)) =
        fun _ => -(2 * π) := funext hc
    have hi : IntegrableOn (fun p => fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1))
        (Icc ((0, 0) : ℝ × ℝ) (1, 1)) := by
      rw [hdiv]
      exact continuous_const.integrableOn_Icc
    have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g
      (fderiv ℝ f) (fderiv ℝ g) (0, 0) (1, 1) ⟨zero_le_one, zero_le_one⟩
      hf.1.continuous.continuousOn hg.1.continuous.continuousOn
      (fun p _ => (hf.1.differentiable (by simp) p).hasFDerivAt)
      (fun p _ => (hg.1.differentiable (by simp) p).hasFDerivAt) hi
    have hx (y : ℝ) : f (1, y) = f (0, y) := by simpa using hf.2.1 0 y
    have hy (x : ℝ) : g (x, 1) = g (x, 0) := by simpa using hg.2.2 x 0
    rw [hdiv] at h
    simp [hx, hy] at h
    rw [Measure.real, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod] at h
    norm_num [Real.volume_Icc] at h
  · have hz : Coefficient (fun _ => 0) :=
      ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨_, _, hz, hz, ?_, ?_⟩
    · intro p
      simp
    · simp [holonomy, neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
