import OMAStatements.S_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hxy hxexp
  have hlogx_ge : 1 / M ≤ Real.log x := by
    calc 1 / M = Real.log (Real.exp (1 / M)) := (Real.log_exp (1 / M)).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hxexp
  have hMlogx_ge : 1 ≤ M * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlogx_ge hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlogx_ge
  have hMlogx_pos : 0 < M * Real.log x := by positivity
  by_contra hlt
  push Not at hlt
  by_cases hy1 : y ≤ 1
  · have hlogy_le : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
    have hmul_le : M * y * Real.log y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlogy_le
    linarith
  · push Not at hy1
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
    have hlogy_lt : Real.log y < Real.log (x / (M * Real.log x)) :=
      Real.log_lt_log hy hlt
    have hmul_lt : M * y * Real.log y <
        M * (x / (M * Real.log x)) * Real.log (x / (M * Real.log x)) := by
      have h1 : M * y < M * (x / (M * Real.log x)) := mul_lt_mul_of_pos_left hlt hM
      exact mul_lt_mul' h1.le hlogy_lt hlogy_pos.le (by positivity)
    have hlog_div : Real.log (x / (M * Real.log x)) =
        Real.log x - Real.log (M * Real.log x) :=
      Real.log_div hx.ne' hMlogx_pos.ne'
    have hlog_Mlogx_nonneg : 0 ≤ Real.log (M * Real.log x) :=
      Real.log_nonneg hMlogx_ge
    have hrhs_le : M * (x / (M * Real.log x)) * Real.log (x / (M * Real.log x)) ≤ x := by
      rw [hlog_div]
      have hcoef : M * (x / (M * Real.log x)) = x / Real.log x := by
        field_simp [hM.ne', hlogx_pos.ne']
      rw [hcoef]
      calc (x / Real.log x) * (Real.log x - Real.log (M * Real.log x))
          ≤ (x / Real.log x) * Real.log x := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = x := div_mul_cancel₀ x hlogx_pos.ne'
    linarith
