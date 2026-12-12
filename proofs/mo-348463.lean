import OMAStatements.S_mo_348463

open MeasureTheory Real OMA.S_mo_348463

private lemma centered (b a c : ℝ) (hb : 0 < b) :
    (∫ z : ℝ, a * (z * exp (-b * z ^ 2)) + c * exp (-b * z ^ 2)) =
      c * √(π / b) := by
  have hi : Integrable (fun z : ℝ => z * exp (-b * z ^ 2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 1) (by norm_num)
  have hz : (∫ z : ℝ, z * exp (-b * z ^ 2)) = 0 := by
    have h := integral_neg_eq_self (fun z : ℝ => z * exp (-b * z ^ 2)) volume
    simp only [neg_sq, neg_mul, integral_neg] at h
    simp only [neg_mul]
    linarith
  rw [integral_add (hi.const_mul a) ((integrable_exp_neg_mul_sq hb).const_mul c),
    integral_const_mul, integral_const_mul, hz, integral_gaussian, mul_zero, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_348463.main := by
  intro x v t ht
  let m := x + v * t
  let s := √(2 * π * t)
  have hs : 0 < s := by unfold s; positivity
  have hp (u y : ℝ) : 0 < gaussDensity u t y :=
    mul_pos (inv_pos.mpr hs) (exp_pos _)
  constructor
  · let b := (2 * t)⁻¹
    have hb : 0 < b := by unfold b; positivity
    let k := (1 / 2 : ℝ) * v ^ 2 * t
    rw [← integral_add_right_eq_self (fun y : ℝ => gaussDensity m t y *
      log (gaussDensity m t y / gaussDensity x t y)) m]
    refine Eq.trans ?_ ((centered b (s⁻¹ * v) (s⁻¹ * k) hb).trans ?_)
    · apply integral_congr_ae
      filter_upwards with z
      have hl : log (gaussDensity m t (z + m) / gaussDensity x t (z + m)) =
          z * v + k := by
        unfold gaussDensity
        rw [mul_div_mul_left _ _ (inv_ne_zero hs.ne'), ← exp_sub, log_exp]
        unfold m k
        field_simp
        ring
      rw [hl]
      unfold gaussDensity
      rw [add_sub_cancel_right, show -(z ^ 2) / (2 * t) = -b * z ^ 2 by
        unfold b; ring]
      unfold s
      ring
    · rw [show π / b = 2 * π * t by unfold b; rw [div_inv_eq_mul]; ring]
      change s⁻¹ * k * s = k
      field_simp
  · simp [div_self (hp m _).ne', m]
