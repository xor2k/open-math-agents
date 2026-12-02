import OMAStatements.S_mo_65973

open OMA.S_mo_65973 MeasureTheory Set

private lemma coverage_at_counterexample :
    wilsonCCCoverage 1 (5 / 2) (1 / 32) = 31 / 32 := by
  classical
  have hzero : wilsonCCLower 1 0 (5 / 2) ≤ 1 / 32 ∧
      1 / 32 ≤ wilsonCCUpper 1 0 (5 / 2) := by
    constructor
    · norm_num [wilsonCCLower]
    · norm_num [wilsonCCUpper]
      have h := Real.sqrt_nonneg (29 : ℝ)
      linarith
  have hone : (1 / 32 : ℝ) < wilsonCCLower 1 1 (5 / 2) := by
    have hs : Real.sqrt (29 : ℝ) < 27 / 5 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    unfold wilsonCCLower
    norm_num
    linarith
  have hout : ¬ (wilsonCCLower 1 1 (5 / 2) ≤ 1 / 32 ∧
      1 / 32 ≤ wilsonCCUpper 1 1 (5 / 2)) := fun h => (not_le_of_gt hone) h.1
  have hrange : Finset.range (1 + 1) = {0, 1} := by decide
  unfold wilsonCCCoverage
  rw [hrange]
  norm_num [Finset.filter_insert, Finset.filter_singleton, hzero, hout]

private lemma nominal_at_counterexample : (31 / 32 : ℝ) < nominalConfidence (5 / 2) := by
  let f : ℝ → ℝ := fun x => Real.exp (-(1 / 2) * x ^ 2)
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs : 2 < s := by
    have hpi := Real.pi_gt_three
    exact (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hf : Integrable f := integrable_exp_neg_mul_sq (by norm_num)
  have htotal : (∫ x in Ioi (0 : ℝ), f x) = s / 2 := by
    simpa only [s, f, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
      using integral_gaussian_Ioi (1 / 2)
  have hsplit := intervalIntegral.integral_interval_add_Ioi
    (a := (0 : ℝ)) (b := (5 / 2 : ℝ)) hf.integrableOn hf.integrableOn
  have hsymm : (∫ x in (-(5 / 2 : ℝ))..0, f x) = ∫ x in (0 : ℝ)..(5 / 2), f x := by
    simpa only [f, neg_sq, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := f) (a := -(5 / 2 : ℝ)) (b := 0))
  have hcentral : nominalConfidence (5 / 2) =
      s⁻¹ * (2 * ∫ x in (0 : ℝ)..(5 / 2), f x) := by
    unfold nominalConfidence
    rw [intervalIntegral.integral_const_mul]
    change s⁻¹ * (∫ x in (-(5 / 2 : ℝ))..(5 / 2), Real.exp (-(x ^ 2) / 2)) = _
    simp_rw [show ∀ x : ℝ, -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by intro x; ring]
    change s⁻¹ * (∫ x in (-(5 / 2 : ℝ))..(5 / 2), f x) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a := -(5 / 2 : ℝ)) (b := 0))
      (hf.intervalIntegrable (a := (0 : ℝ)) (b := 5 / 2)), hsymm, two_mul]
  -- The tangent line to the exponent at 5/2 bounds the exponent from above.
  have htail : (∫ x in Ioi (5 / 2 : ℝ), f x) ≤ Real.exp (-(25 / 8)) / (5 / 2) := by
    calc
      (∫ x in Ioi (5 / 2 : ℝ), f x) ≤
          ∫ x in Ioi (5 / 2 : ℝ), Real.exp (25 / 8) * Real.exp (-(5 / 2) * x) := by
        apply setIntegral_mono_on hf.integrableOn
          ((integrableOn_exp_mul_Ioi (by norm_num) _).const_mul _) measurableSet_Ioi
        intro x _
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (x - 5 / 2)]
      _ = Real.exp (-(25 / 8)) / (5 / 2) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(5 / 2 : ℝ) < 0)]
        rw [show -(5 / 2 : ℝ) * (5 / 2) = -(25 / 4) by norm_num]
        rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]
        norm_num
  have hexp : Real.exp (-(25 / 8)) < (1 / 16 : ℝ) := by
    have hbase : (8 / 3 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpos : (16 : ℝ) < Real.exp (25 / 8) := calc
      (16 : ℝ) < (8 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (25 / 8) := Real.exp_le_exp.mpr (by norm_num)
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).2 hpos
  rw [hcentral, inv_mul_eq_div, lt_div_iff₀ (by linarith : 0 < s)]
  rw [htotal] at hsplit
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro h
  have hc := h 1 (by norm_num) (5 / 2) (by norm_num) (1 / 32) (by norm_num) (by norm_num)
  rw [coverage_at_counterexample] at hc
  exact (not_le_of_gt nominal_at_counterexample) hc
