import OMAStatements.S_mo_287506
import Mathlib

open OMA.S_mo_287506
open Filter
open scoped Topology

private lemma abs_arctan_le (u : ℝ) : |Real.arctan u| ≤ |u| := by
  have bound (z : ℝ) : ‖deriv Real.arctan z‖ ≤ 1 := by
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg z])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.arctan) (x := 0) (y := u) (s := Set.univ)
    (fun z _ => Real.differentiableAt_arctan z) (fun z _ => bound z)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using h

private lemma iterate_doubleTangent (u : ℝ) (j : ℕ) :
    doubleTangent^[j] u = Real.tan ((2 : ℝ) ^ j * Real.arctan u) := by
  induction j with
  | zero => simp [Real.tan_arctan]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, doubleTangent, pow_succ' (2 : ℝ) j, mul_assoc,
      Real.tan_two_mul]

private lemma scaled_angle_bound (x : ℝ) (n j : ℕ) :
    |(2 : ℝ) ^ j * Real.arctan (x / (2 : ℝ) ^ n)| ≤
      (2 : ℝ) ^ j * |x| / (2 : ℝ) ^ n := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ n)] using
    abs_arctan_le (x / (2 : ℝ) ^ n)

-- The odd Taylor series of arctangent factors as u times a power series in u².
private noncomputable def arctanCoefficients (k : ℕ) : ℝ :=
  (-1) ^ k / ((2 * k + 1 : ℕ) : ℝ)

private noncomputable def arctanKernel : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum arctanCoefficients

private lemma analyticAt_arctanKernel : AnalyticAt ℝ arctanKernel 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ arctanCoefficients
  have hr : 1 ≤ p.radius := by
    apply p.le_radius_of_bound (r := 1) 1
    intro k
    simp only [p, NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm,
      arctanCoefficients, norm_div, norm_pow, norm_neg, norm_one]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 (by norm_cast; omega)
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).analyticAt

private lemma arctanKernel_zero : arctanKernel 0 = 1 := by
  simp [arctanKernel, FormalMultilinearSeries.ofScalarsSum_zero, arctanCoefficients]

private lemma mul_arctanKernel_sq {u : ℝ} (hu : ‖u‖ < 1) :
    u * arctanKernel (u ^ 2) = Real.arctan u := by
  rw [arctanKernel, FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left,
    ← (Real.hasSum_arctan hu).tsum_eq]
  apply tsum_congr
  intro k
  rw [smul_eq_mul, arctanCoefficients, pow_succ u (2 * k), pow_mul u 2 k]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_287506.main := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · intro n j hj
    have hp : (2 : ℝ) ^ j * 2 ≤ 2 ^ n := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hj
    let a := (2 : ℝ) ^ j * Real.arctan (x / (2 : ℝ) ^ n)
    have ha : |a| < Real.pi / 4 := by
      calc
        |a| ≤ (2 : ℝ) ^ j * |x| / 2 ^ n := scaled_angle_bound x n j
        _ < (2 : ℝ) ^ j * (Real.pi / 2) / 2 ^ n := by gcongr
        _ ≤ Real.pi / 4 := by
          apply (div_le_iff₀ (by positivity)).2
          nlinarith [mul_le_mul_of_nonneg_left hp Real.pi_pos.le]
    have htanUpper : Real.tan a < 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [(abs_lt.mp ha).1, Real.pi_pos])
        (by linarith [Real.pi_pos]) (abs_lt.mp ha).2
    have htanLower : -1 < Real.tan a := by
      rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [(abs_lt.mp ha).2, Real.pi_pos]) (abs_lt.mp ha).1
    rw [iterate_doubleTangent]
    change 0 < 1 - Real.tan a ^ 2
    nlinarith [mul_pos (sub_pos.mpr htanUpper) (by linarith : 0 < 1 + Real.tan a)]
  · intro n
    have ha : |(2 : ℝ) ^ n * Real.arctan (x / (2 : ℝ) ^ n)| < Real.pi / 2 := by
      apply lt_of_le_of_lt (scaled_angle_bound x n n)
      rwa [mul_comm, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
    rw [tangentApprox, iterate_doubleTangent, Real.arctan_tan (abs_lt.mp ha).1 (abs_lt.mp ha).2,
      mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), Real.tan_arctan]
    exact mul_div_cancel₀ _ (by positivity)
  · -- For large n, evaluation at t = 4⁻ⁿ gives the angle after n doublings.
    let angle : ℝ → ℝ := fun t => x * arctanKernel (x ^ 2 * t)
    have hzero : angle 0 = x := by simp [angle, arctanKernel_zero]
    have hangle : AnalyticAt ℝ angle 0 := by
      have hk : AnalyticAt ℝ (fun t : ℝ => arctanKernel (x ^ 2 * t)) 0 :=
        analyticAt_arctanKernel.fun_comp_of_eq (by fun_prop) (by simp)
      dsimp [angle]
      fun_prop
    have htan : AnalyticAt ℝ Real.tan x := by
      have h := Real.analyticAt_sin.div Real.analyticAt_cos
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)).ne'
      have heq : Real.tan = Real.sin / Real.cos := funext Real.tan_eq_sin_div_cos
      rwa [heq]
    refine ⟨fun t => Real.tan x - Real.tan (angle t),
      analyticAt_const.sub (htan.fun_comp_of_eq hangle hzero), by simp [hzero], ?_⟩
    have ht : Tendsto (fun n : ℕ => x * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).const_mul x
    have he : ∀ᶠ n : ℕ in atTop, ‖x / (2 : ℝ) ^ n‖ < 1 := by
      have hnorm : Tendsto (fun n : ℕ => ‖x * (1 / 2 : ℝ) ^ n‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using ht.norm
      have hh := hnorm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      simpa [div_pow, div_eq_mul_inv] using hh
    filter_upwards [he] with n hn
    have hs : (x / (2 : ℝ) ^ n) ^ 2 = x ^ 2 * (1 / 4 : ℝ) ^ n := by
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num [div_pow, div_eq_mul_inv]
    have h := congrArg ((2 : ℝ) ^ n * ·) (mul_arctanKernel_sq hn)
    rw [hs, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)] at h
    change angle ((1 / 4 : ℝ) ^ n) = _ at h
    rw [tangentApprox, iterate_doubleTangent, h]
    ring
