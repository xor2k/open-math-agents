import OMAStatements.S_mo_415175
open OMA.S_mo_415175
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hθ, hzero, hbound⟩
  have hc : Continuous density := by
    unfold density
    fun_prop
  have hp (u : ℝ) : 0 < density u := by
    unfold density
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  have hi : 0 < ∫ u in (1 : ℝ)..2, density u := by
    have hab : (1 : ℝ) < 2 := by norm_num
    have hpos' : ∀ u ∈ Set.Ioo (1 : ℝ) 2, 0 < density u :=
      fun u _ => hp u
    have hint : IntervalIntegrable density MeasureTheory.volume 1 2 :=
      hc.intervalIntegrable _ _
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hint hpos' hab
  have hint01 : IntervalIntegrable density MeasureTheory.volume 0 1 :=
    hc.intervalIntegrable _ _
  have hint12 : IntervalIntegrable density MeasureTheory.volume 1 2 :=
    hc.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
  have hΦ : Φ 1 < Φ 2 := by
    unfold Φ
    linarith
  let d := |Φ 1 - Φ 2|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hΦ.ne)
  have hθ0 : ContinuousAt θ 0 := hθ.continuousAt
  obtain ⟨δ, hδ, hδbound⟩ := Metric.continuousAt_iff.mp hθ0 d hd
  let s : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hhalf : 0 < δ / 2 := by positivity
  have hsr : 0 < (s : ℝ) := hhalf
  have hs : 0 < s := hsr
  have hdist : dist s (0 : ℝ≥0) < δ := by
    change dist (δ / 2) (0 : ℝ) < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf]
    linarith
  have hsmall := hδbound hdist
  rw [hzero] at hsmall
  change dist (θ s : ℝ) 0 < d at hsmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (θ s).coe_nonneg] at hsmall
  have hsqrt := Real.sqrt_pos.2 hsr
  have hb := hbound s hs (Real.sqrt s - s)
  rw [sub_add_cancel, div_self hsqrt.ne', mul_div_cancel_right₀ _ hsqrt.ne'] at hb
  exact (not_lt_of_ge hb) hsmall
