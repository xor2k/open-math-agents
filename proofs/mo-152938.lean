import OMAStatements.S_mo_152938

open MeasureTheory Set
open scoped ENNReal

/-- The coefficient `x⁻²` is locally bounded on `(0, 1)` and has a
nonintegrable singularity at zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_152938.main := by
  refine ⟨fun x : ℝ => (x ^ 2)⁻¹, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.pow 2).contDiffOn).inv fun x hx =>
      pow_ne_zero 2 (ne_of_gt (mem_Ioo.mp hx).1)
  · simp [Real.volume_Ioo]
  · intro H hH x hx
    have hx0 := (mem_Ioo.mp hx).1
    let C : ℝ := ((x / 2) ^ 2)⁻¹
    have hC : 0 < C := by positivity
    refine ⟨min (x / 2) (H / (2 * C)), by positivity, fun r _ hrδ => ?_⟩
    have hrx := hrδ.trans_le (min_le_left _ _)
    have hrH := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp
      (hrδ.trans_le (min_le_right _ _))
    -- adapted from `dyadic_integral_bound` in proofs/mo-475420.lean
    calc
      (∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖(y ^ 2)⁻¹‖)
          ≤ ∫⁻ _ in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal C := by
        apply setLIntegral_mono measurable_const
        intro y hy
        have hyBall := hy.1
        rw [Real.ball_eq_Ioo] at hyBall
        have hyx := (mem_Ioo.mp hyBall).1
        have hxy : x / 2 ≤ y := by linarith
        rw [Real.norm_of_nonneg (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hxy 2))
      _ ≤ ∫⁻ _ in Metric.ball x r, ENNReal.ofReal C :=
        lintegral_mono_set inter_subset_left
      _ = ENNReal.ofReal (C * (2 * r)) := by
        rw [setLIntegral_const, Real.volume_ball, ENNReal.ofReal_mul hC.le]
      _ < ENNReal.ofReal H := (ENNReal.ofReal_lt_ofReal_iff hH).2 (by linarith)
  · by_contra h
    have hint : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioo 0 1) :=
      ⟨(show Measurable (fun x : ℝ => (x ^ 2)⁻¹) by fun_prop).aestronglyMeasurable,
        (hasFiniteIntegral_iff_norm _).2 (lt_top_iff_ne_top.mpr h)⟩
    -- adapted from `dens_int` in proofs/mo-326993.lean
    have hpow : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioo 0 1) := by
      refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioo
      rw [Real.rpow_neg (mem_Ioo.mp hx).1.le, Real.rpow_two]
    exact (by norm_num : ¬ (-1 : ℝ) < -2)
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hpow)
