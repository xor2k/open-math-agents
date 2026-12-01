import OMAStatements.S_mo_255229
import Mathlib

namespace OMA.P_mo_255229

open MeasureTheory Set intervalIntegral S_mo_255229

private theorem continuous_beta_integrand {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Continuous (fun u : ℝ => u ^ s * (1 - u) ^ (1 - s)) :=
  (Real.continuous_rpow_const hs.1).mul
    ((Real.continuous_rpow_const (sub_nonneg.mpr hs.2)).comp
      (continuous_const.sub continuous_id))

private theorem beta_lower {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 / 6 : ℝ) ≤ betaFn (1 + s) (1 + (1 - s)) := by
  have hid : IntervalIntegrable (fun u : ℝ => u) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hsq : IntervalIntegrable (fun u : ℝ => u ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hpoly : (∫ u in (0 : ℝ)..1, u * (1 - u)) = 1 / 6 := by
    calc
      _ = ∫ u in (0 : ℝ)..1, u - u ^ 2 := by
        apply integral_congr
        intro u _
        ring
      _ = _ := by rw [integral_sub hid hsq, integral_id, integral_pow]; norm_num
  unfold betaFn
  simp only [add_sub_cancel_left]
  rw [← hpoly]
  refine integral_mono_on_of_le_Ioo zero_le_one
    ((continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    ((continuous_beta_integrand hs).intervalIntegrable _ _) ?_
  intro u hu
  have h₁ : u ≤ u ^ s := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le hs.2
  have h₂ : 1 - u ≤ (1 - u) ^ (1 - s) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hu.2) (by linarith [hu.1])
        (by linarith [hs.1] : 1 - s ≤ 1)
  exact mul_le_mul h₁ h₂ (sub_nonneg.mpr hu.2.le) (Real.rpow_nonneg hu.1.le _)

private theorem continuous_beta :
    ContinuousOn (fun s : ℝ => betaFn (1 + s) (1 + (1 - s))) (Icc 0 1) := by
  simp only [betaFn, add_sub_cancel_left, integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine continuousOn_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro s hs
    exact (continuous_beta_integrand hs).aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with u hu
    have h₁ := Real.rpow_le_one hu.1.le hu.2.le hs.1
    have h₂ := Real.rpow_le_one (sub_nonneg.mpr hu.2.le) (by linarith [hu.1])
      (sub_nonneg.mpr hs.2)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)]
    exact mul_le_one₀ h₁ (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) h₂
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with u hu
    exact ((Real.continuous_const_rpow hu.1.ne').mul
      ((Real.continuous_const_rpow (sub_pos.mpr hu.2).ne').comp
        (continuous_const.sub continuous_id))).continuousOn

private theorem lhs_upper : lhs (15 / 16) (1 / 2) 1 ≤ 3 / 16 := by
  have hsubset : Icc (15 / 16 : ℝ) 1 ⊆ Icc 0 1 :=
    Icc_subset_Icc_left (by norm_num)
  have hnum (s : ℝ) : (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (1 - s) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), add_sub_cancel, Real.rpow_one]
  have hcont : ContinuousOn (fun s : ℝ => (1 / 2 : ℝ) / betaFn (1 + s) (1 + (1 - s)))
      (Icc (15 / 16) 1) :=
    continuousOn_const.div (continuous_beta.mono hsubset) fun s hs =>
      (lt_of_lt_of_le (by norm_num) (beta_lower (hsubset hs))).ne'
  have ht : (15 / 16 : ℝ) ≤ 1 := by norm_num
  have hbound : (∫ s in (15 / 16 : ℝ)..1, (1 / 2 : ℝ) / betaFn (1 + s) (1 + (1 - s))) ≤
      ∫ _ in (15 / 16 : ℝ)..1, (3 : ℝ) := by
    refine integral_mono_on ht (hcont.intervalIntegrable_of_Icc ht) (by simp) ?_
    intro s hs
    have hb := beta_lower (hsubset hs)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hb)]
    linarith
  unfold lhs
  simp only [mul_one, one_mul, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hnum]
  convert hbound using 1
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

private theorem integrable_incomplete (a : ℝ) :
    IntervalIntegrable (fun u : ℝ => u ^ (-1 / 16 : ℝ) * (1 - u) ^ (1 / 16 : ℝ))
      volume 0 a :=
  (intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 16)).mul_continuousOn
    (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 16)).comp
      (continuous_const.sub continuous_id)).continuousOn)

private theorem incomplete_lower {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x - x ^ 2 / 2 ≤ incBeta x (15 / 16) (1 + (1 - 15 / 16)) := by
  have hlinear : (∫ u in (0 : ℝ)..x, 1 - u) = x - x ^ 2 / 2 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x := by simp
    have hid : IntervalIntegrable (fun u : ℝ => u) volume 0 x :=
      continuous_id.intervalIntegrable _ _
    rw [integral_sub hconst hid, integral_one, integral_id]
    norm_num
  unfold incBeta
  simp only [show (15 / 16 - 1 : ℝ) = -1 / 16 by norm_num,
    show (1 + (1 - 15 / 16) - 1 : ℝ) = 1 / 16 by norm_num]
  rw [← hlinear]
  refine integral_mono_on_of_le_Ioo hx₀
    ((continuous_const.sub continuous_id).intervalIntegrable _ _) (integrable_incomplete x) ?_
  intro u hu
  have hu₁ := hu.2.trans_le hx₁
  have h₁ : (1 : ℝ) ≤ u ^ (-1 / 16 : ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hu.1 hu₁.le (by norm_num : (-1 / 16 : ℝ) ≤ 0)
  have h₂ : 1 - u ≤ (1 - u) ^ (1 / 16 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hu₁) (by linarith [hu.1])
        (by norm_num : (1 / 16 : ℝ) ≤ 1)
  calc
    1 - u = 1 * (1 - u) := (one_mul _).symm
    _ ≤ _ := mul_le_mul h₁ h₂ (sub_nonneg.mpr hu₁.le) (Real.rpow_nonneg hu.1.le _)

private theorem beta_upper : betaFn (15 / 16) (1 + (1 - 15 / 16)) ≤ 16 / 15 := by
  unfold betaFn
  simp only [show (15 / 16 - 1 : ℝ) = -1 / 16 by norm_num,
    show (1 + (1 - 15 / 16) - 1 : ℝ) = 1 / 16 by norm_num]
  have hr : (-1 : ℝ) < -1 / 16 := by norm_num
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, u ^ (-1 / 16 : ℝ) := by
      refine integral_mono_on zero_le_one (integrable_incomplete 1) (intervalIntegrable_rpow' hr) ?_
      intro u hu
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1 _)
        (Real.rpow_le_one (sub_nonneg.mpr hu.2) (by linarith [hu.1]) (by norm_num))
    _ = _ := by
      rw [integral_rpow (Or.inl hr)]
      norm_num [Real.zero_rpow]

private theorem regularized_lower :
    (45 / 128 : ℝ) ≤ incBeta (1 / 2) (15 / 16) (1 + (1 - 15 / 16)) /
      betaFn (15 / 16) (1 + (1 - 15 / 16)) := by
  have hb : (0 : ℝ) < betaFn (15 / 16) (1 + (1 - 15 / 16)) := by
    change 0 < incBeta 1 (15 / 16) (1 + (1 - 15 / 16))
    linarith [incomplete_lower (x := 1) zero_le_one le_rfl]
  have hi := incomplete_lower (x := 1 / 2) (by norm_num) (by norm_num)
  rw [le_div_iff₀ hb]
  linarith [beta_upper]

end OMA.P_mo_255229

/-- At `t = 15/16`, `p = 1/2` and `φ = 1`, the integral in `s` is strictly smaller than both
versions of the incomplete beta function. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255229.main) := by
  intro h
  have hl := P_mo_255229.lhs_upper
  rcases h with h | h
  · have he := h (15 / 16) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    simp only [mul_one, one_mul] at he
    have hi := P_mo_255229.incomplete_lower (x := 1 / 2) (by norm_num) (by norm_num)
    rw [he] at hl
    linarith
  · have he := h (15 / 16) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    simp only [mul_one, one_mul] at he
    rw [he] at hl
    linarith [P_mo_255229.regularized_lower]
