import OMAReductions.R_oeis_a073330_R1_H2_R1

open Filter Finset Real Topology

private theorem log_prod_fact (n : ℕ) :
    ∑ k ∈ Icc 1 n, log (k : ℝ) = log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by positivity), add_comm]

theorem OMA.solution : OMA.R_oeis_a073330_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a073330_R1_H2_R1.H1
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => 1 - (log (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hlog.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpos := Real.log_pos hn1
    have hp := Real.log_nonneg (show (1:ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    rw [log_prod_fact, le_div_iff₀ (by positivity : 0 < (n:ℝ) * log n)]
    have he : (1 - (log (n:ℝ))⁻¹) * (n * log n) = n * log n - n := by
      field_simp
      <;> ring
    rw [he]
    linarith [Stirling.le_log_factorial_stirling (show n ≠ 0 by omega)]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpos := Real.log_pos hn1
    rw [log_prod_fact, div_le_iff₀ (by positivity : 0 < (n:ℝ) * log n), one_mul, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
