import OMAStatements.S_mo_392589
open OMA.S_mo_392589
open MeasureTheory Set Filter
namespace Mo392589

lemma log_int (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ k * Real.log x) volume 0 1 := by
  have h : IntervalIntegrable Real.log volume (0 : ℝ) 1 := intervalIntegral.intervalIntegrable_log'
  exact h.continuousOn_mul ((continuous_id.pow k).continuousOn)

lemma moment (k : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ k * Real.log x) = -(1 / ((k : ℝ) + 1)^2) := by
  let d : ℝ := (k : ℝ) + 1
  have hd : d ≠ 0 := by dsimp [d]; positivity
  let F : ℝ → ℝ := fun x => (x ^ (k + 1) * (Real.log x - d⁻¹)) / d
  have hF : F = fun x : ℝ => (x ^ k * (x * Real.log x) - x ^ (k + 1) * d⁻¹) / d := by
    funext x
    dsimp [F]
    rw [pow_succ]
    ring
  have hc : Continuous F := by
    rw [hF]
    exact (((continuous_id.pow k).mul Real.continuous_mul_log).sub
      ((continuous_id.pow (k + 1)).mul continuous_const)).div_const d
  have hdiff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ k * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have hh := (((hasDerivAt_pow (k + 1) x).mul
      ((Real.hasDerivAt_log hx0).sub_const d⁻¹)).div_const d)
    convert hh using 1 <;> try rfl
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    change x ^ k * Real.log x =
      (d * x ^ k * (Real.log x - d⁻¹) + x ^ (k + 1) * x⁻¹) / d
    rw [pow_succ]
    field_simp
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hdiff
    (log_int k)]
  dsimp [F]
  simp [pow_succ, div_eq_mul_inv, d]

end Mo392589
namespace Mo392589

lemma choose_eq (n : ℕ) :
    Ring.choose (-(1 / 2) : ℝ) n =
      (ascPochhammer ℝ n).eval (1 / 2) / (n.factorial : ℝ) * (-1)^n := by
  have hmulti (a : ℝ) (n : ℕ) : Ring.multichoose a n =
      (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by
    apply (eq_div_iff (by positivity : (n.factorial : ℝ) ≠ 0)).2
    rw [mul_comm, ← nsmul_eq_mul, ← Polynomial.ascPochhammer_smeval_eq_eval]
    exact BinomialRing.factorial_nsmul_multichoose a n
  unfold Ring.choose
  rw [hmulti, ← descPochhammer_eval_eq_ascPochhammer ℝ]
  have h : (descPochhammer ℝ n).eval (-(1 / 2)) =
      (ascPochhammer ℝ n).eval (1 / 2) * (-1)^n := by
    induction n with
    | zero => simp [descPochhammer, ascPochhammer]
    | succ n ih =>
      rw [descPochhammer_succ_eval, ascPochhammer_succ_eval, ih, pow_succ]
      ring
  rw [h]
  ring

lemma binom (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => Ring.choose (-(1 / 2) : ℝ) n * x ^ (4 * n))
      ((Real.sqrt (1 + x ^ 4))⁻¹) := by
  have hx4 : x ^ 4 < 1 := by
    simpa using (pow_lt_pow_left₀ hx.2 hx.1.le (by decide : (4 : ℕ) ≠ 0))
  have hm : x ^ 4 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hx4
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2))).hasSum hm
  simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.ofFn_const,
    List.prod_replicate, ← pow_mul] at h
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ 1 + x ^ 4)]
  exact h

end Mo392589
namespace Mo392589

lemma poch_pos (a : ℝ) (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp [ascPochhammer]
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

lemma poch_le (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp [ascPochhammer]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((n : ℝ) + 1)]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

lemma poch_quarter (n : ℕ) :
    (ascPochhammer ℝ n).eval (5 / 4) =
      (4 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 4) := by
  induction n with
  | zero => simp [ascPochhammer]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_succ]
    ring

lemma coeff (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 4) *
      (ascPochhammer ℝ n).eval (1 / 2) /
      ((ascPochhammer ℝ n).eval (5 / 4) * (ascPochhammer ℝ n).eval (5 / 4) *
        (n.factorial : ℝ)) * (-1)^n =
      Ring.choose (-(1 / 2) : ℝ) n / ((4 : ℝ) * n + 1)^2 := by
  have ha := ne_of_gt (poch_pos (1 / 4) (by norm_num) n)
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hd : (4 : ℝ) * n + 1 ≠ 0 := by positivity
  rw [poch_quarter, choose_eq]
  field_simp
  <;> ring

lemma choose_bound (n : ℕ) : |Ring.choose (-(1 / 2) : ℝ) n| ≤ 1 := by
  have h := (poch_pos (1 / 2) (by norm_num) n).le
  rw [choose_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (div_nonneg h (by positivity))]
  exact (div_le_one (by positivity)).2 (poch_le n)

end Mo392589
open Mo392589

theorem OMA.solution : type_of% @OMA.S_mo_392589.main := by
  change (∫ x in (0 : ℝ)..1, Real.log x / Real.sqrt (1 + x ^ 4)) =
    -hyp3F2 (1 / 4) (1 / 4) (1 / 2) (5 / 4) (5 / 4) (-1)
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let c : ℕ → ℝ := Ring.choose (-(1 / 2) : ℝ)
  let f : ℕ → ℝ → ℝ := fun n x => c n * (x ^ (4 * n) * Real.log x)
  have hf (n : ℕ) : Integrable (f n) μ := (log_int (4 * n)).1.const_mul (c n)
  have hm (n : ℕ) :
      (∫ x, x ^ (4 * n) * Real.log x ∂μ) = -(1 / ((4 : ℝ) * n + 1)^2) := by
    simpa [intervalIntegral.integral_of_le zero_le_one, μ, Nat.cast_mul] using moment (4 * n)
  have hn (n : ℕ) :
      (∫ x, ‖f n x‖ ∂μ) = |c n| * (1 / ((4 : ℝ) * n + 1)^2) := by
    calc
      _ = ∫ x, |c n| * -(x ^ (4 * n) * Real.log x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
        have hsign : x ^ (4 * n) * Real.log x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1.le _) (Real.log_nonpos hx.1.le hx.2)
        dsimp only [f]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hsign]
      _ = _ := by rw [integral_const_mul, integral_neg, hm, neg_neg]
  have hs : Summable (fun n => ∫ x, ‖f n x‖ ∂μ) := by
    have H : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).2
          (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
    apply H.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    rw [hn]
    calc
      _ ≤ 1 * (1 / ((4 : ℝ) * n + 1)^2) :=
        mul_le_mul_of_nonneg_right (choose_bound n) (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        have h : (0 : ℝ) ≤ n := by positivity
        linarith
  have he : ∀ᵐ x ∂μ, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    simpa using (measure_singleton (μ := μ) (1 : ℝ))
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ x, Real.log x / Real.sqrt (1 + x ^ 4) ∂μ) = _
  calc
    _ = ∫ x, ∑' n, f n x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc, he] with x hx hx1
      have hh := (binom x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩).mul_right (Real.log x)
      rw [div_eq_mul_inv, mul_comm (Real.log x)]
      simpa only [c, f, mul_assoc] using hh.tsum_eq.symm
    _ = ∑' n, ∫ x, f n x ∂μ := (integral_tsum_of_summable_integral_norm hf hs).symm
    _ = _ := by
      unfold hyp3F2
      simp only [coeff]
      rw [← tsum_neg]
      apply tsum_congr
      intro n
      simp only [f, integral_const_mul, hm, c]
      ring
