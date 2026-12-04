import OMAStatements.S_mo_84019
open OMA.S_mo_84019

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  let s := Real.sqrt (x ^ 2 - 1)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := by linarith
  have hs2 : s ^ 2 = x ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0])
  let a := x + s
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith
  have ha0 : 0 < a := by linarith
  have hap : a * (x - s) = 1 := by
    dsimp [a]
    nlinarith
  have hia : a⁻¹ = x - s := by
    calc
      a⁻¹ = a⁻¹ * (a * (x - s)) := by rw [hap, mul_one]
      _ = x - s := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha0), one_mul]
  change y = Real.log a ↔ 0 ≤ y ∧ Real.cosh y = x
  constructor
  · rintro rfl
    refine ⟨Real.log_nonneg ha, ?_⟩
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log ha0, hia]
    dsimp [a]
    ring
  · rintro ⟨hy, hc⟩
    have he : 1 ≤ Real.exp y := by simpa using Real.exp_le_exp.mpr hy
    have hmul : (Real.exp y + (Real.exp y)⁻¹) * Real.exp y =
        (2 * x) * Real.exp y := by
      apply congrArg (fun z : ℝ => z * Real.exp y)
      rw [Real.cosh_eq, Real.exp_neg] at hc
      linarith
    rw [add_mul, inv_mul_cancel₀ (Real.exp_ne_zero y)] at hmul
    have hz : (Real.exp y - a) * (Real.exp y - (x - s)) = 0 := by
      dsimp [a]
      nlinarith
    have ht : Real.exp y = a := by
      rcases mul_eq_zero.mp hz with h | h
      · exact sub_eq_zero.mp h
      · have hsmall : Real.exp y = x - s := sub_eq_zero.mp h
        have hprod : a * Real.exp y = 1 := by rw [hsmall, hap]
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr he)]
    rw [← ht, Real.log_exp]
