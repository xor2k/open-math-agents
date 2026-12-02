import OMAStatements.S_mo_275775
import Mathlib

open OMA.S_mo_275775
open Real Set Filter
open scoped Topology

private lemma nonneg_of_nonneg_deriv {f f' : ℝ → ℝ}
    (hderiv : ∀ y ∈ Ico 0 (π / 2), HasDerivAt f (f' y) y)
    (hnonneg : ∀ y ∈ Ico 0 (π / 2), 0 ≤ f' y)
    (hzero : f 0 = 0) {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ico 0 (π / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hderiv y (interior_subset hy)).deriv]; exact hnonneg y (interior_subset hy))
  simpa only [hzero] using hmono (left_mem_Ico.mpr (by positivity)) hx hx.1

private lemma cos_pos_on_interval {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (by linarith [pi_pos]) hx.1, hx.2⟩

private lemma tan_cubic_le {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) :
    x + x ^ 3 / 3 ≤ tan x := by
  apply sub_nonneg.mp
  apply nonneg_of_nonneg_deriv (f := fun y => tan y - (y + y ^ 3 / 3))
    (f' := fun y => 1 / cos y ^ 2 - (1 + y ^ 2)) _ _ _ hx
  · intro y hy
    have h := (hasDerivAt_tan (cos_pos_on_interval hy).ne').fun_sub
      ((hasDerivAt_id y).fun_add (((hasDerivAt_id y).pow 3).div_const 3))
    change HasDerivAt (fun z : ℝ => tan z - (z + z ^ 3 / 3)) _ y at h
    convert h using 1
    simp [id]
  · intro y hy
    have hc := (cos_pos_on_interval hy).ne'
    have hsec : 1 / cos y ^ 2 = 1 + tan y ^ 2 := by
      rw [tan_eq_sin_div_cos]
      field_simp
      linarith [sin_sq_add_cos_sq y]
    have hsq := pow_le_pow_left₀ hy.1 (le_tan hy.1 hy.2) 2
    linarith
  · simp

-- Integrating the cubic lower bound for tangent gives the quartic logarithmic bound.
private lemma quartic_le_neg_log_cos {x : ℝ} (hx : x ∈ Ico 0 (π / 2)) :
    x ^ 2 + x ^ 4 / 6 ≤ -2 * log (cos x) := by
  apply sub_nonneg.mp
  apply nonneg_of_nonneg_deriv (f := fun y => -2 * log (cos y) - (y ^ 2 + y ^ 4 / 6))
    (f' := fun y => 2 * tan y - (2 * y + 2 * y ^ 3 / 3)) _ _ _ hx
  · intro y hy
    have hlog : HasDerivAt (fun z => log (cos z)) (-tan y) y := by
      simpa [tan_eq_sin_div_cos, neg_div] using (hasDerivAt_cos y).log (cos_pos_on_interval hy).ne'
    have h := (hlog.const_mul (-2)).fun_sub
      (((hasDerivAt_id y).pow 2).fun_add (((hasDerivAt_id y).pow 4).div_const 6))
    change HasDerivAt (fun z : ℝ => -2 * log (cos z) - (z ^ 2 + z ^ 4 / 6)) _ y at h
    convert h using 1
    simp [id]
    ring
  · intro y hy
    linarith [tan_cubic_le hy]
  · simp

private lemma log_bound (m : ℕ) (hm : 4 ≤ m) :
    6 * log 4 / ((m : ℝ) * (m + 1)) <
      (π / ((m : ℝ) + 1)) ^ 2 + (π / ((m : ℝ) + 1)) ^ 4 / 6 := by
  have hlog : log 4 < 1.387 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have hpi2 : 9.85 < π ^ 2 := by
    have hp : (3.14 : ℝ) ^ 2 < π ^ 2 := by gcongr; exact pi_gt_d2
    linarith only [hp]
  have hpi4 : 97 < π ^ 4 := by
    have hp : (9.85 : ℝ) ^ 2 < (π ^ 2) ^ 2 := by gcongr
    rw [← pow_mul] at hp
    linarith only [hp]
  rcases eq_or_lt_of_le hm with rfl | hm
  · norm_num [div_pow]
    linarith only [hpi2, hpi4, hlog]
  rcases eq_or_lt_of_le (show 5 ≤ m by omega) with rfl | hm
  · norm_num [div_pow]
    linarith only [hpi2, hpi4, hlog]
  have hm' : (6 : ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have hc : 0 < (m : ℝ) + 1 := by positivity
  have hlinear : 6 * log 4 * ((m : ℝ) + 1) < π ^ 2 * m := by
    calc
      _ < (6 / 7 * π ^ 2) * ((m : ℝ) + 1) :=
        mul_lt_mul_of_pos_right (by linarith only [hlog, hpi2]) hc
      _ ≤ _ := by
        have hratio : (6 : ℝ) / 7 * ((m : ℝ) + 1) ≤ m := by linarith only [hm']
        nlinarith only [mul_le_mul_of_nonneg_right hratio (sq_nonneg π)]
  -- For m ≥ 6 the quadratic term alone gives strict inequality.
  have hsquare : 6 * log 4 / ((m : ℝ) * (m + 1)) < (π / ((m : ℝ) + 1)) ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hlinear hc]
  exact hsquare.trans_le (le_add_of_nonneg_right (by positivity))

private lemma beraha_lt_power (m : ℕ) (hm : 4 ≤ m) : berahaNext m < power m := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  let x := π / ((m : ℝ) + 1)
  have hx : x ∈ Ico 0 (π / 2) := by
    refine ⟨by dsimp [x]; positivity, ?_⟩
    dsimp [x]
    apply div_lt_div_of_pos_left pi_pos (by norm_num)
    linarith
  have hc := cos_pos_on_interval hx
  have hlog := (log_bound m hm).trans_le (quartic_le_neg_log_cos hx)
  change 4 * cos x ^ 2 < (4 : ℝ) ^ charge m
  rw [← log_lt_log_iff (by positivity) (rpow_pos_of_pos (by norm_num) _),
    log_mul (by norm_num) (pow_ne_zero _ hc.ne'), log_pow, log_rpow (by norm_num), charge]
  change 6 * log 4 / ((m : ℝ) * (m + 1)) < -2 * log (cos x) at hlog
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  norm_num
  linarith only [hlog]

private lemma equal_at_two : berahaNext 2 = power 2 := by
  norm_num [berahaNext, power, charge, cos_pi_div_three]

private lemma equal_at_three : berahaNext 3 = power 3 := by
  norm_num [berahaNext, power, charge, cos_pi_div_four, div_pow, sq_sqrt]

private lemma exp_slope :
    Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_exp 0).tendsto_slope_zero

private lemma sin_slope :
    Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_sin 0).tendsto_slope_zero

private lemma gap_limit :
    Tendsto (fun m : ℕ => (m : ℝ) * (m + 1) * (power m - berahaNext m))
      atTop (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
  let den (m : ℕ) := (m : ℝ) * (m + 1)
  let x (m : ℕ) := π / ((m : ℝ) + 1)
  let u (m : ℕ) := -(6 * log 4) / den m
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsucc : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    hcast.atTop_add tendsto_const_nhds
  have hden : Tendsto den atTop atTop := hcast.atTop_mul_atTop₀ hsucc
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < (m : ℝ) :=
    (eventually_gt_atTop 0).mono fun _ hm => by exact_mod_cast hm
  have hu_ne (m : ℕ) (hm : 0 < (m : ℝ)) : u m ≠ 0 :=
    div_ne_zero (ne_of_lt (by linarith)) (by dsimp [den]; positivity)
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
      (hden.const_div_atTop _) ?_
    filter_upwards [hpos] with m hm
    exact hu_ne m hm
  have hx : Tendsto x atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x
      (hsucc.const_div_atTop _) (Eventually.of_forall fun m => ?_)
    exact div_ne_zero pi_ne_zero (by positivity)
  have hratio : Tendsto (fun m : ℕ => (m : ℝ) / (m + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsucc.const_div_atTop 1)
    rw [sub_zero] at h
    refine h.congr fun m => ?_
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hExp := (exp_slope.comp hu).const_mul (-(6 * log 4))
  have hSin := (hratio.mul ((sin_slope.comp hx).pow 2)).const_mul (π ^ 2)
  have h := (hExp.add hSin).const_mul (4 : ℝ)
  simp only [mul_one, one_pow, ← sub_eq_add_neg, add_comm (-(6 * log 4))] at h
  refine h.congr' ?_
  filter_upwards [hpos] with m hm
  have hpow : power m = 4 * exp (u m) := by
    rw [power, rpow_def_of_pos (by norm_num), charge,
      show log 4 * (1 - 6 / den m) = log 4 + u m by dsimp [u]; ring,
      exp_add, exp_log (by norm_num)]
  have he : den m * (exp (u m) - 1) = -(6 * log 4) * ((exp (u m) - 1) / u m) := by
    have hdenm : den m ≠ 0 := by dsimp [den]; positivity
    rw [← mul_div_assoc, eq_div_iff (hu_ne m hm)]
    change den m * (exp (u m) - 1) * (-(6 * log 4) / den m) = _
    field_simp
  have hs : den m * sin (x m) ^ 2 =
      π ^ 2 * ((m : ℝ) / (m + 1) * (sin (x m) / x m) ^ 2) := by
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp [den, x]
    field_simp
  symm
  calc
    _ = 4 * (den m * (exp (u m) - 1) + den m * sin (x m) ^ 2) := by
      change den m * (power m - 4 * cos (x m) ^ 2) = _
      rw [hpow, cos_sq']
      ring
    _ = _ := by
      rw [he, hs]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := by
  refine ⟨?_, gap_limit⟩
  intro m hm
  rcases eq_or_lt_of_le hm with rfl | hm
  · simp [equal_at_two]
  rcases eq_or_lt_of_le (show 3 ≤ m by omega) with rfl | hm
  · simp [equal_at_three]
  have h := beraha_lt_power m (by omega)
  exact ⟨h.le, ⟨fun he => (h.ne he).elim, fun he => by omega⟩⟩
