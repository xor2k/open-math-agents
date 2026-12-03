import OMAStatements.S_arxiv_2501_15026
open OMA.S_arxiv_2501_15026
open MeasureTheory Metric Set
open scoped ENNReal

namespace OMA.S_arxiv_2501_15026

lemma sphere_factor (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ =
      (n + 1 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) := by
  have h : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere univ =
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞) *
        volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    exact Measure.toSphere_apply_univ volume
  rw [Measure.real, h, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp [Measure.real]

lemma dims (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by
  simp

lemma radial (n : ℕ) (R : ℝ) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R, deflection (n + 1) R ‖x‖) =
    ((n + 1 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1)) *
      ∫ y in Ioo 0 R, y ^ n * deflection (n + 1) R y := by
  rw [← integral_indicator measurableSet_ball]
  let f : ℝ → ℝ := (Iio R).indicator (deflection (n + 1) R)
  have heq : (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).indicator
    (fun x => deflection (n + 1) R ‖x‖) = fun x => f ‖x‖ := by
    funext x
    simp [f, indicator, mem_ball, dist_zero_right]
  rw [heq, integral_fun_norm_addHaar, dims]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul, ← mul_assoc]
  congr 1
  unfold f
  have hi : Ioo (0 : ℝ) R = Iio R ∩ Ioi 0 := by ext y; simp [and_comm]
  rw [hi, ← Measure.restrict_restrict measurableSet_Iio, ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    by_cases hy : y < R <;> simp [indicator, hy])

lemma radial_value (n : ℕ) (R : ℝ) (hR : 0 < R) :
    (∫ y in Ioo 0 R, y ^ n * deflection (n + 1) R y) =
      R ^ (n + 5) / (((n : ℝ) + 1) ^ 2 * (n + 3) ^ 2 * (n + 5)) := by
  have hchange : (∫ y in Ioo 0 R, y ^ n * deflection (n + 1) R y) =
      ∫ y in (0 : ℝ)..R, y ^ n * deflection (n + 1) R y := by
    rw [intervalIntegral.integral_of_le hR.le]
    have hs : Ioo (0 : ℝ) R =ᵐ[(volume : Measure ℝ)] Ioc 0 R := Ioo_ae_eq_Ioc
    rw [Measure.restrict_congr_set hs]
  rw [hchange]
  have hpoly (y : ℝ) : y ^ n * deflection (n + 1) R y =
      (R ^ 4 * y ^ n - (2 * R ^ 2) * y ^ (n + 2) + y ^ (n + 4)) /
        (8 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
    unfold deflection
    push_cast
    simp only [pow_add, ← mul_div_assoc]
    ring
  simp_rw [hpoly]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [integral_pow, integral_pow, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero,
      Nat.cast_add, Nat.cast_ofNat, pow_add]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    field_simp
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

end OMA.S_arxiv_2501_15026

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15026.main := by
  intro n R hR
  rw [radial, sphere_factor, radial_value n R hR]
