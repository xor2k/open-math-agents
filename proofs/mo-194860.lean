import OMAStatements.S_mo_194860

open OMA.S_mo_194860
open MeasureTheory

/-- The Lagrangian tangent-plane test is invariant under scaling by a nonzero constant,
as in Michael Bächtold's observation on MathOverflow question 194860. On a ball,
change of variables gives an obstruction because its area is finite and positive. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro h
  let U := Metric.ball (0 : Plane) 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hlag : ∀ T, lag 1 T ↔ lag 2 T := by
    intro T
    simp [lag, omega, mul_eq_zero]
  obtain ⟨f, _, hf, _, _, _, hsmooth, _, homega⟩ :=
    h U hU 1 2 (by norm_num) (by norm_num) hlag
  have hdet (x : Plane) (hx : x ∈ U) : (fderiv ℝ f x).det = (1 : ℝ) / 2 := by
    let B := Pi.basisFun ℝ (Fin 2)
    have hω := homega x hx (B 0) (B 1)
    change (fderiv ℝ f x).toLinearMap.det = _
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    have hentry (i j : Fin 2) :
        LinearMap.toMatrix B B (fderiv ℝ f x).toLinearMap i j =
          fderiv ℝ f x (B j) i := by
      simp [B]
    simp only [hentry]
    have hunit : omega 1 (B 0) (B 1) = 1 := by
      norm_num [B, omega, Pi.single_apply]
    rw [hunit] at hω
    unfold omega at hω
    nlinarith only [hω]
  have hderiv (x : Plane) (hx : x ∈ U) :
      HasFDerivWithinAt f (fderiv ℝ f x) U x :=
    (((hsmooth.differentiableOn (by simp)) x hx).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have hvol :
      (∫⁻ x in U, ENNReal.ofReal |(fderiv ℝ f x).det|) = volume U := by
    simpa only [hf.image_eq] using
      lintegral_abs_det_fderiv_eq_addHaar_image volume hU.measurableSet hderiv hf.injOn
  have hhalf :
      (∫⁻ x in U, ENNReal.ofReal |(fderiv ℝ f x).det|) =
        ENNReal.ofReal (1 / 2) * volume U := by
    calc
      _ = ∫⁻ _ in U, ENNReal.ofReal (1 / 2) :=
        setLIntegral_congr_fun hU.measurableSet fun x hx => by
          rw [hdet x hx, abs_of_nonneg (by norm_num)]
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hlt : ENNReal.ofReal (1 / 2) * volume U < 1 * volume U :=
    ENNReal.mul_lt_mul_left (Metric.measure_ball_pos volume
      (0 : Plane) zero_lt_one).ne' measure_ball_ne_top (by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        norm_num)
  rw [← hhalf, hvol, one_mul] at hlt
  exact lt_irrefl _ hlt
