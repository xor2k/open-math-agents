import OMAStatements.S_arxiv_2302_10249

open OMA.S_arxiv_2302_10249
open MeasureTheory Filter
open scoped ENNReal

namespace OMA.RenyiProof

lemma moment_pos {α : Type} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : ℝ} (hp : 0 ≤ p) :
    0 < renyiMoment p μ ν := by
  classical
  by_cases h : μ ≪ ν
  · rw [renyiMoment, if_pos h]
    apply pos_iff_ne_zero.mpr
    intro hz
    have hzero := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp
      (Measure.measurable_rnDeriv μ ν).aemeasurable hz
    have hint : (∫⁻ x, μ.rnDeriv ν x ∂ν) = 0 :=
      (lintegral_congr_ae hzero).trans lintegral_zero_fun
    rw [Measure.lintegral_rnDeriv h, measure_univ] at hint
    exact one_ne_zero hint
  · rw [renyiMoment, if_neg h]
    exact ENNReal.zero_lt_top

lemma mul_rpow_succ (x : ℝ≥0∞) (r : ℝ) (hr : 0 ≤ r) :
    x * x ^ r = x ^ (1 + r) := by
  rw [ENNReal.rpow_add_of_nonneg 1 r zero_le_one hr, ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
lemma moment_bound_of_ac {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hμν : μ ≪ ν) (hνπ : ν ≪ π) {q l : ℝ}
    (hq : 1 < q) (hl : 0 < l) (hl1 : l < 1) :
    renyiMoment q μ π ≤
      renyiMoment (q / l) μ ν ^ l *
        renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
  classical
  let f := μ.rnDeriv ν
  let g := ν.rnDeriv π
  let p : ℝ := q / l
  let r : ℝ := (q - 1) / (1 - l)
  have hl' : 0 < 1 - l := sub_pos.mpr hl1
  have hq' : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  have hq0 : 0 ≤ q := by linarith
  have hr : 0 ≤ r := div_nonneg hq' hl'.le
  have hp_mul : p * l = q := div_mul_cancel₀ _ hl.ne'
  have hr_mul : r * (1 - l) = q - 1 := div_mul_cancel₀ _ hl'.ne'
  have hr_add : 1 + r = (q - l) / (1 - l) := by
    dsimp [r]
    field_simp [hl'.ne'] <;> ring
  have hf : Measurable f := Measure.measurable_rnDeriv μ ν
  have hg : Measurable g := Measure.measurable_rnDeriv ν π
  have hfr : Measurable (fun x => f x ^ p) := hf.pow_const p
  have hgr : Measurable (fun x => g x ^ r) := hg.pow_const r
  have hprod : Measurable (fun x => f x ^ q * g x ^ (q - 1)) :=
    (hf.pow_const q).mul (hg.pow_const (q - 1))
  have hchain : (fun x => f x * g x) =ᵐ[π] μ.rnDeriv π :=
    Measure.rnDeriv_mul_rnDeriv (κ := π) hμν
  have hleft : (∫⁻ x, μ.rnDeriv π x ^ q ∂π) =
      ∫⁻ x, f x ^ q * g x ^ (q - 1) ∂ν := by
    calc
      _ = ∫⁻ x, (f x * g x) ^ q ∂π := by
        apply lintegral_congr_ae
        filter_upwards [hchain] with x hx
        change f x * g x = μ.rnDeriv π x at hx
        rw [hx]
      _ = ∫⁻ x, g x * (f x ^ q * g x ^ (q - 1)) ∂π := by
        apply lintegral_congr
        intro x
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0,
          mul_left_comm (g x) (f x ^ q), mul_rpow_succ _ _ hq',
          show (1 + (q - 1) : ℝ) = q by ring]
      _ = _ := lintegral_rnDeriv_mul hνπ hprod.aemeasurable
  have hright : (∫⁻ x, g x ^ r ∂ν) =
      ∫⁻ x, ν.rnDeriv π x ^ ((q - l) / (1 - l)) ∂π := by
    calc
      _ = ∫⁻ x, g x * g x ^ r ∂π :=
        (lintegral_rnDeriv_mul hνπ hgr.aemeasurable).symm
      _ = _ := by
        apply lintegral_congr
        intro x
        change g x * g x ^ r = g x ^ ((q - l) / (1 - l))
        rw [mul_rpow_succ _ _ hr, hr_add]
  simp only [renyiMoment, if_pos (hμν.trans hνπ), if_pos hμν, if_pos hνπ]
  rw [hleft, ← hright]
  simpa only [← ENNReal.rpow_mul, hp_mul, hr_mul] using
    (ENNReal.lintegral_mul_norm_pow_le (μ := ν) hfr.aemeasurable hgr.aemeasurable
      hl.le hl'.le (show l + (1 - l) = 1 by ring))

lemma moment_bound {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {q l : ℝ} (hq : 1 < q) (hl : 0 < l) (hl1 : l < 1) :
    renyiMoment q μ π ≤
      renyiMoment (q / l) μ ν ^ l *
        renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
  classical
  have hl' : 0 < 1 - l := sub_pos.mpr hl1
  by_cases hμν : μ ≪ ν
  · by_cases hνπ : ν ≪ π
    · exact moment_bound_of_ac μ ν π hμν hνπ hq hl hl1
    · have htop : renyiMoment ((q - l) / (1 - l)) ν π = ⊤ := by
        simp only [renyiMoment, if_neg hνπ]
      have hp : 0 ≤ q / l := div_nonneg (by linarith) hl.le
      have hpos := ENNReal.rpow_pos_of_nonneg (moment_pos μ ν hp) hl.le
      rw [htop, ENNReal.top_rpow_of_pos hl', ENNReal.mul_top hpos.ne']
      exact le_top
  · have htop : renyiMoment (q / l) μ ν = ⊤ := by
      simp only [renyiMoment, if_neg hμν]
    have hp : 0 ≤ (q - l) / (1 - l) := div_nonneg (by linarith) hl'.le
    have hpos := ENNReal.rpow_pos_of_nonneg (moment_pos ν π hp) hl'.le
    rw [htop, ENNReal.top_rpow_of_pos hl, ENNReal.top_mul hpos.ne']
    exact le_top

lemma coe_mul_add_of_pos (a : ℝ) (ha : 0 < a) (x y : EReal) :
    (a : EReal) * (x + y) = (a : EReal) * x + (a : EReal) * y := by
  induction x using EReal.rec <;> induction y using EReal.rec <;>
    simp only [EReal.bot_add, EReal.add_bot, EReal.top_add_top, EReal.top_add_coe,
      EReal.coe_add_top, EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_top_of_pos ha,
      ← EReal.coe_mul, ← EReal.coe_add, mul_add]

end OMA.RenyiProof

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α m μ ν π hμ hν hπ q l hq hl hl1
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  have hl' : 0 < 1 - l := sub_pos.mpr hl1
  have hql : 0 < q - l := by linarith
  have ha : 0 < (q - 1)⁻¹ := inv_pos.mpr hq'
  have hc₁ : (q - 1)⁻¹ * l =
      ((q - l) / (q - 1)) * (q / l - 1)⁻¹ := by
    have horder : q / l - 1 = (q - l) / l := by
      field_simp [hl.ne'] <;> ring
    rw [horder, inv_div]
    field_simp [hq'.ne', hql.ne'] <;> ring
  have hc₂ : (q - 1)⁻¹ * (1 - l) =
      ((q - l) / (1 - l) - 1)⁻¹ := by
    have horder : (q - l) / (1 - l) - 1 = (q - 1) / (1 - l) := by
      field_simp [hl'.ne'] <;> ring
    rw [horder, inv_div]
    field_simp [hq'.ne'] <;> ring
  have hlog := ENNReal.log_le_log (OMA.RenyiProof.moment_bound μ ν π hq hl hl1)
  simp only [ENNReal.log_mul_add, ENNReal.log_rpow] at hlog
  unfold renyi
  calc
    _ ≤ (((q - 1)⁻¹ : ℝ) : EReal) *
        ((l : EReal) * ENNReal.log (renyiMoment (q / l) μ ν) +
          ((1 - l : ℝ) : EReal) * ENNReal.log (renyiMoment ((q - l) / (1 - l)) ν π)) :=
      mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr ha.le)
    _ = _ := by
      rw [OMA.RenyiProof.coe_mul_add_of_pos _ ha]
      simp only [← mul_assoc, ← EReal.coe_mul, hc₁, hc₂]
