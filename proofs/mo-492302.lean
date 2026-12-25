import OMAStatements.S_mo_492302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_492302.main := by
  intro F hF a b
  have hcont : Continuous F := hF.continuous
  have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hint : ∀ x y : ℝ, IntervalIntegrable F MeasureTheory.volume x y :=
    fun x y => hcont.intervalIntegrable x y
  have hderiv_int : IntervalIntegrable (deriv F) MeasureTheory.volume a b :=
    (hF.continuous_deriv (by norm_num)).intervalIntegrable a b
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) hderiv_int]
  let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, F t
  have hG : ∀ x : ℝ, HasDerivAt G (F x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hint 0 x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hb : Filter.Tendsto (fun δ : ℝ => δ⁻¹ * (G b - G (b - δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F b)) := by
    have h1 := (hG b).tendsto_slope_zero_left
    have hneg : Filter.Tendsto (fun δ : ℝ => -δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Iio 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact Set.mem_Iio.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hδ))
    have h2 := h1.comp hneg
    refine h2.congr fun δ => ?_
    simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg, inv_neg, neg_mul]
    ring
  have ha : Filter.Tendsto (fun δ : ℝ => δ⁻¹ * (G (a + δ) - G a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F a)) := by
    simpa only [smul_eq_mul] using (hG a).tendsto_slope_zero_right
  have hsub := hb.sub ha
  refine hsub.congr fun δ => ?_
  have h1 : ∫ x in (b - δ)..b, F x = G b - G (b - δ) := by
    dsimp only [G]
    rw [intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 (b - δ))]
  have h2 : ∫ x in a..(a + δ), F x = G (a + δ) - G a := by
    dsimp only [G]
    rw [intervalIntegral.integral_interval_sub_left (hint 0 (a + δ)) (hint 0 a)]
  rw [h1, h2]
  ring
