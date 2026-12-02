import OMAStatements.S_mo_437442

theorem OMA.solution : type_of% @OMA.S_mo_437442.main := by
  intro hsum
  have hnot : ¬ Summable (fun p : Nat.Primes => (p : ℝ) ^ (-1 : ℝ)) := by
    rw [Nat.Primes.summable_rpow]
    norm_num
  apply hnot
  set c : ℝ := Real.log 2 / Real.sqrt (Real.exp 1)
  have hc_pos : 0 < c := by
    apply div_pos
    · exact Real.log_pos (by norm_num)
    · exact Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hbound : Summable (fun p : Nat.Primes => c * (p : ℝ) ^ (-1 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hsum
    · positivity
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have hprod_gt : 1 < Real.exp 1 * (p : ℝ) := by nlinarith
      have hsqrt_gt : 1 < Real.sqrt (Real.exp 1 * (p : ℝ)) := by
        nth_rw 1 [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) hprod_gt
      have harg_pos : 0 < 1 - 1 / Real.sqrt (Real.exp 1 * (p : ℝ)) := by
        rw [sub_pos, div_lt_one (by linarith)]
        exact hsqrt_gt
      have hlog_le : Real.log (1 - 1 / Real.sqrt (Real.exp 1 * (p : ℝ))) ≤
          - (1 / Real.sqrt (Real.exp 1 * (p : ℝ))) := by
        linarith [Real.log_le_sub_one_of_pos harg_pos]
      have hneglog_ge : 1 / Real.sqrt (Real.exp 1 * (p : ℝ)) ≤
          -Real.log (1 - 1 / Real.sqrt (Real.exp 1 * (p : ℝ))) := by
        linarith
      have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
        rw [Real.sqrt_le_left hp_pos.le]
        nlinarith
      have hsqrt_prod_le : Real.sqrt (Real.exp 1 * (p : ℝ)) ≤ Real.sqrt (Real.exp 1) * (p : ℝ) := by
        rw [Real.sqrt_mul (Real.exp_pos 1).le]
        exact mul_le_mul_of_nonneg_left hsqrt_p_le (Real.sqrt_nonneg _)
      have hinv_le : 1 / (Real.sqrt (Real.exp 1) * (p : ℝ)) ≤
          1 / Real.sqrt (Real.exp 1 * (p : ℝ)) := by
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrt_prod_le
      have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul_le : (1 / (Real.sqrt (Real.exp 1) * (p : ℝ))) * Real.log 2 ≤
          -Real.log (1 - 1 / Real.sqrt (Real.exp 1 * (p : ℝ))) * Real.log (p : ℝ) := by
        exact mul_le_mul (hinv_le.trans hneglog_ge) hlogp_ge hlog2_pos.le
          (le_trans (by positivity) (hinv_le.trans hneglog_ge))
      have heq : c * (p : ℝ) ^ (-1 : ℝ) = (1 / (Real.sqrt (Real.exp 1) * (p : ℝ))) * Real.log 2 := by
        rw [Real.rpow_neg_one]
        dsimp [c]
        ring
      rw [heq]
      exact hmul_le
  have hmul : Summable (fun p : Nat.Primes => c⁻¹ * (c * (p : ℝ) ^ (-1 : ℝ))) :=
    hbound.mul_left c⁻¹
  refine hmul.congr (fun p => ?_)
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
