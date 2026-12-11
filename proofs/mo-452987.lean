import OMAStatements.S_mo_452987

namespace OMA.S_mo_452987_sol

open OMA.S_mo_452987

lemma norm_cos_le_exp_norm (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos]
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by
        simp [Complex.norm_exp]
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by
        gcongr
        · exact (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
        · exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
    _ = Real.exp ‖z‖ := by ring

lemma norm_sin_le_exp_norm (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sin]
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one]
        gcongr
        exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by
        simp [Complex.norm_exp]
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by
        gcongr
        · exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
        · exact (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
    _ = Real.exp ‖z‖ := by ring

lemma summable_nat_pow_mul_rpow_sq_sub_one {r A : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hA : 0 ≤ A) (k : ℕ) :
    Summable (fun n : ℕ => (n + 1 : ℝ) ^ k * r ^ ((n + 1) ^ 2 - 1) * A ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => (n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 1)) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h0
  have htend : Filter.Tendsto (fun n : ℕ => r ^ n * A) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const A
  have hev : ∀ᶠ n in Filter.cofinite, r ^ n * A ≤ 1 / 2 := by
    rw [Nat.cofinite_eq_atTop]
    exact htend.eventually (Iic_mem_nhds (by norm_num))
  refine Summable.of_norm_bounded_eventually hgeom ?_
  filter_upwards [hev] with n hn
  have hnonneg : 0 ≤ (n + 1 : ℝ) ^ k * r ^ ((n + 1) ^ 2 - 1) * A ^ (n + 1) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hpow : r ^ ((n + 1) ^ 2 - 1) ≤ r ^ (n * (n + 1)) := by
    apply pow_le_pow_of_le_one hr0 hr1.le
    have hsq : n * (n + 1) + 1 ≤ (n + 1) ^ 2 := by nlinarith
    omega
  calc (n + 1 : ℝ) ^ k * r ^ ((n + 1) ^ 2 - 1) * A ^ (n + 1)
      ≤ (n + 1 : ℝ) ^ k * r ^ (n * (n + 1)) * A ^ (n + 1) := by gcongr
    _ = (n + 1 : ℝ) ^ k * (r ^ n * A) ^ (n + 1) := by
        rw [pow_mul, mul_pow, mul_assoc]
    _ ≤ (n + 1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 1) := by
        gcongr

lemma norm_angle_le (w : ℂ) (n : ℕ) :
    ‖angle w n‖ ≤ 2 * (n + 1 : ℝ) * ‖w‖ := by
  rw [angle, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  push_cast
  rfl

lemma summable_thetaTerm_norm (v q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n => ‖thetaTerm v q n‖) := by
  have hS := summable_nat_pow_mul_rpow_sq_sub_one (norm_nonneg q) hq (Real.exp_nonneg (2 * ‖v‖)) 0
  refine hS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [thetaTerm, norm_mul, norm_pow]
  have h1 : ‖q‖ ^ exponent n ≤ ‖q‖ ^ (exponent n - 1) := by
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    exact Nat.sub_le _ _
  have h2 : ‖Complex.cos (angle v n)‖ ≤ (Real.exp (2 * ‖v‖)) ^ (n + 1) := by
    refine (norm_cos_le_exp_norm _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc ‖angle v n‖ ≤ 2 * (n + 1 : ℝ) * ‖v‖ := norm_angle_le v n
      _ = ((n + 1 : ℕ) : ℝ) * (2 * ‖v‖) := by push_cast; ring
  calc ‖q‖ ^ exponent n * ‖Complex.cos (angle v n)‖
      ≤ ‖q‖ ^ (exponent n - 1) * (Real.exp (2 * ‖v‖)) ^ (n + 1) := by gcongr
    _ = (n + 1 : ℝ) ^ 0 * ‖q‖ ^ ((n + 1) ^ 2 - 1) * (Real.exp (2 * ‖v‖)) ^ (n + 1) := by
        simp [exponent]

lemma summable_vTerm_norm (v q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n => ‖vTerm v q n‖) := by
  have hS := (summable_nat_pow_mul_rpow_sq_sub_one (norm_nonneg q) hq
    (Real.exp_nonneg (2 * ‖v‖)) 1).mul_left 2
  refine hS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [vTerm, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat,
    Complex.norm_natCast, norm_pow]
  have h1 : ‖q‖ ^ exponent n ≤ ‖q‖ ^ (exponent n - 1) := by
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    exact Nat.sub_le _ _
  have h2 : ‖Complex.sin (angle v n)‖ ≤ (Real.exp (2 * ‖v‖)) ^ (n + 1) := by
    refine (norm_sin_le_exp_norm _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc ‖angle v n‖ ≤ 2 * (n + 1 : ℝ) * ‖v‖ := norm_angle_le v n
      _ = ((n + 1 : ℕ) : ℝ) * (2 * ‖v‖) := by push_cast; ring
  calc 2 * ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ exponent n * ‖Complex.sin (angle v n)‖
      ≤ 2 * (n + 1 : ℝ) * ‖q‖ ^ (exponent n - 1) * (Real.exp (2 * ‖v‖)) ^ (n + 1) := by
        push_cast; gcongr
    _ = 2 * ((n + 1 : ℝ) ^ 1 * ‖q‖ ^ ((n + 1) ^ 2 - 1) * (Real.exp (2 * ‖v‖)) ^ (n + 1)) := by
        simp [exponent]; ring

lemma summable_qTerm_norm (v q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n => ‖qTerm v q n‖) := by
  have hS := summable_nat_pow_mul_rpow_sq_sub_one (norm_nonneg q) hq (Real.exp_nonneg (2 * ‖v‖)) 2
  refine hS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [qTerm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  have h2 : ‖Complex.cos (angle v n)‖ ≤ (Real.exp (2 * ‖v‖)) ^ (n + 1) := by
    refine (norm_cos_le_exp_norm _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc ‖angle v n‖ ≤ 2 * (n + 1 : ℝ) * ‖v‖ := norm_angle_le v n
      _ = ((n + 1 : ℕ) : ℝ) * (2 * ‖v‖) := by push_cast; ring
  calc ((exponent n : ℕ) : ℝ) * ‖q‖ ^ (exponent n - 1) * ‖Complex.cos (angle v n)‖
      ≤ (n + 1 : ℝ) ^ 2 * ‖q‖ ^ ((n + 1) ^ 2 - 1) * (Real.exp (2 * ‖v‖)) ^ (n + 1) := by
        simp only [exponent, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        gcongr

lemma hasDerivAt_theta_v (v q : ℂ) (hq : ‖q‖ < 1) :
    HasDerivAt (fun w => theta w q) (2 * ∑' n, vTerm v q n) v := by
  have hsum_v : Summable (fun n => thetaTerm v q n) :=
    (summable_thetaTerm_norm v q hq).of_norm
  have hu : Summable (fun n : ℕ =>
      2 * ((n + 1 : ℝ) ^ 1 * ‖q‖ ^ ((n + 1) ^ 2 - 1) * (Real.exp (2 * (‖v‖ + 1))) ^ (n + 1))) :=
    (summable_nat_pow_mul_rpow_sq_sub_one (norm_nonneg q) hq
      (Real.exp_nonneg (2 * (‖v‖ + 1))) 1).mul_left 2
  have hderiv_tsum : HasDerivAt (fun w => ∑' n, thetaTerm w q n) (∑' n, vTerm v q n) v := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n w => thetaTerm w q n) (g' := fun n w => vTerm w q n)
      hu Metric.isOpen_ball (convex_ball v 1).isPreconnected ?_ ?_
      (Metric.mem_ball_self zero_lt_one) hsum_v (Metric.mem_ball_self zero_lt_one)
    · intro n w _
      have hang : HasDerivAt (fun z => angle z n) (2 * ((n + 1 : ℕ) : ℂ)) w := by
        simpa [angle] using (hasDerivAt_id w).const_mul (2 * ((n + 1 : ℕ) : ℂ))
      have hcos : HasDerivAt (fun z => Complex.cos (angle z n))
          (-Complex.sin (angle w n) * (2 * ((n + 1 : ℕ) : ℂ))) w :=
        (Complex.hasDerivAt_cos (angle w n)).comp w hang
      have hterm : HasDerivAt (fun z => thetaTerm z q n)
          (q ^ exponent n * (-Complex.sin (angle w n) * (2 * ((n + 1 : ℕ) : ℂ)))) w :=
        hcos.const_mul (q ^ exponent n)
      exact hterm.congr_deriv (by rw [vTerm]; ring)
    · intro n w hw
      have hw_norm : ‖w‖ ≤ ‖v‖ + 1 := by
        have hw' : ‖w - v‖ < 1 := dist_eq_norm w v ▸ Metric.mem_ball.mp hw
        calc ‖w‖ = ‖(w - v) + v‖ := by simp
          _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ 1 + ‖v‖ := by linarith
          _ = ‖v‖ + 1 := add_comm _ _
      rw [vTerm, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast, norm_pow]
      have h1 : ‖q‖ ^ exponent n ≤ ‖q‖ ^ (exponent n - 1) := by
        apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
        exact Nat.sub_le _ _
      have h2 : ‖Complex.sin (angle w n)‖ ≤ (Real.exp (2 * (‖v‖ + 1))) ^ (n + 1) := by
        refine (norm_sin_le_exp_norm _).trans ?_
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        calc ‖angle w n‖ ≤ 2 * (n + 1 : ℝ) * ‖w‖ := norm_angle_le w n
          _ ≤ 2 * (n + 1 : ℝ) * (‖v‖ + 1) := by gcongr
          _ = ((n + 1 : ℕ) : ℝ) * (2 * (‖v‖ + 1)) := by push_cast; ring
      calc 2 * ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ exponent n * ‖Complex.sin (angle w n)‖
          ≤ 2 * (n + 1 : ℝ) * ‖q‖ ^ (exponent n - 1) *
              (Real.exp (2 * (‖v‖ + 1))) ^ (n + 1) := by
            push_cast; gcongr
        _ = 2 * ((n + 1 : ℝ) ^ 1 * ‖q‖ ^ ((n + 1) ^ 2 - 1) *
              (Real.exp (2 * (‖v‖ + 1))) ^ (n + 1)) := by
            simp [exponent]; ring
  simpa [theta] using (hderiv_tsum.const_mul 2).const_add 1

lemma hasDerivAt_theta_q (v q : ℂ) (hq : ‖q‖ < 1) :
    HasDerivAt (theta v) (2 * ∑' n, qTerm v q n) q := by
  set r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr : ‖q‖ < r := by dsimp [r]; linarith
  have hq_mem : q ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hqr
  have hsum_q : Summable (fun n => thetaTerm v q n) :=
    (summable_thetaTerm_norm v q hq).of_norm
  have hu : Summable (fun n : ℕ =>
      (n + 1 : ℝ) ^ 2 * r ^ ((n + 1) ^ 2 - 1) * (Real.exp (2 * ‖v‖)) ^ (n + 1)) :=
    summable_nat_pow_mul_rpow_sq_sub_one hr0 hr1 (Real.exp_nonneg (2 * ‖v‖)) 2
  have hderiv_tsum : HasDerivAt (fun s => ∑' n, thetaTerm v s n) (∑' n, qTerm v q n) q := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n s => thetaTerm v s n) (g' := fun n s => qTerm v s n)
      hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected ?_ ?_ hq_mem hsum_q hq_mem
    · intro n s _
      have hpow : HasDerivAt (fun z : ℂ => z ^ exponent n)
          ((exponent n : ℂ) * s ^ (exponent n - 1)) s :=
        hasDerivAt_pow (exponent n) s
      simpa [thetaTerm, qTerm] using hpow.mul_const (Complex.cos (angle v n))
    · intro n s hs
      have hs_le : ‖s‖ ≤ r := by
        simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hs).le
      rw [qTerm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have h2 : ‖Complex.cos (angle v n)‖ ≤ (Real.exp (2 * ‖v‖)) ^ (n + 1) := by
        refine (norm_cos_le_exp_norm _).trans ?_
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        calc ‖angle v n‖ ≤ 2 * (n + 1 : ℝ) * ‖v‖ := norm_angle_le v n
          _ = ((n + 1 : ℕ) : ℝ) * (2 * ‖v‖) := by push_cast; ring
      have hpow_le : ‖s‖ ^ (exponent n - 1) ≤ r ^ ((n + 1) ^ 2 - 1) := by
        simpa [exponent] using pow_le_pow_left₀ (norm_nonneg s) hs_le (exponent n - 1)
      have hcoe : ((exponent n : ℕ) : ℝ) = (n + 1 : ℝ) ^ 2 := by
        simp [exponent]
      rw [hcoe]
      gcongr
  exact (hderiv_tsum.const_mul 2).const_add 1

end OMA.S_mo_452987_sol

theorem OMA.solution : type_of% @OMA.S_mo_452987.main := by
  intro v q C hq _
  have hv_deriv : deriv (fun w => OMA.S_mo_452987.theta w q) v =
      2 * ∑' n, OMA.S_mo_452987.vTerm v q n :=
    (OMA.S_mo_452987_sol.hasDerivAt_theta_v v q hq).deriv
  have hq_deriv : deriv (OMA.S_mo_452987.theta v) q =
      2 * ∑' n, OMA.S_mo_452987.qTerm v q n :=
    (OMA.S_mo_452987_sol.hasDerivAt_theta_q v q hq).deriv
  refine ⟨OMA.S_mo_452987_sol.summable_thetaTerm_norm v q hq,
    OMA.S_mo_452987_sol.summable_vTerm_norm v q hq,
    OMA.S_mo_452987_sol.summable_qTerm_norm v q hq, ?_, ?_, ?_⟩
  · rw [hv_deriv]
  · rw [hq_deriv]
  · rw [hv_deriv, hq_deriv]
