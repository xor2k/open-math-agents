import OMAStatements.S_mo_179708

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open OMA.S_mo_179708 (stock shifted)

theorem OMA.solution : type_of% @OMA.S_mo_179708.main := by
  intro Ω _ P Q _ _ Z hZ s θ θhat β α hs hθ hθhat _ hαβ T hT _ hPQ _
  let c : ℝ := θhat / θ * s
  let b : ℝ := (β - α) / θ * (T : ℝ)
  let r : ℝ := Real.log (b / c) + (T : ℝ) / 2
  have hc : 0 < c := mul_pos (div_pos hθhat hθ) hs
  have hT' : 0 < (T : ℝ) := hT
  have hb : 0 < b := mul_pos (div_pos (sub_pos.mpr hαβ) hθ) hT'
  have hlaw : HasLaw (Z T) (gaussianReal 0 T) P := by
    first
    | exact hZ.hasLaw_eval T
    | exact hZ.isPreBrownianReal.hasLaw_eval T
    | exact hZ.toIsPreBrownianReal.hasLaw_eval T
    | exact?
  have htail : 0 < P {ω | Z T ω < r} := by
    rw [hlaw.measure_eq (p := fun x => x < r) measurableSet_Iio]
    refine pos_iff_ne_zero.mpr (fun hz => ?_)
    have hv := gaussianReal_absolutelyContinuous' 0 hT.ne' hz
    change volume (Set.Iio r) = 0 at hv
    rw [Real.volume_Iio] at hv
    exact ENNReal.top_ne_zero hv
  have hsub : {ω | Z T ω < r} ⊆ {ω | shifted s θ θhat β α Z T ω < 0} := by
    intro ω hω
    have hz : Z T ω - (T : ℝ) / 2 < Real.log (b / c) :=
      sub_lt_iff_lt_add.mpr hω
    have he := (Real.lt_log_iff_exp_lt (div_pos hb hc)).mp hz
    have hm : c * Real.exp (Z T ω - (T : ℝ) / 2) < b := by
      simpa only [mul_comm c] using (lt_div_iff₀ hc).mp he
    change shifted s θ θhat β α Z T ω < 0
    rw [shifted, stock, ← mul_assoc]
    exact sub_neg.mpr hm
  have hneg : 0 < Q {ω | shifted s θ θhat β α Z T ω < 0} := by
    refine pos_iff_ne_zero.mpr (fun hz => ?_)
    have hp := hPQ hz
    exact (htail.trans_le (measure_mono hsub)).ne' hp
  refine ⟨hneg, ?_⟩
  rintro ⟨a, W, ha, _, heq⟩
  have hae : ∀ᵐ ω ∂Q, ¬ shifted s θ θhat β α Z T ω < 0 := by
    filter_upwards [heq T le_rfl] with ω hω
    exact not_lt_of_ge (hω ▸ (mul_pos ha (Real.exp_pos _)).le)
  exact hneg.ne' (by simpa only [not_not] using ae_iff.mp hae)
