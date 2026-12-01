import OMAStatements.S_arxiv_1904_10858

open MeasureTheory OMA.S_arxiv_1904_10858
open scoped ENNReal

private theorem lintegral_translate_mul_le_maximal
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    (μ : Measure E) {p q : ℝ} (hpq : p.HolderConjugate q)
    {g k : E → ℝ≥0∞} (hg : Measurable g) (hk : Measurable k)
    (r : Set.Ioi (0 : ℝ)) {c : ℝ≥0∞}
    (hc : (∫⁻ s, k s ^ q ∂ballAverage μ r) ^ (1 / q) ≤ c) (y : E) :
    (∫⁻ s, g (y - s) * k s ∂ballAverage μ r) ≤ c * maximal μ p g y := by
  have hsub : Measurable (fun s : E => y - s) := measurable_const.sub measurable_id
  have hr : (∫⁻ s, g (y - s) ^ p ∂ballAverage μ r) ^ (1 / p) ≤ maximal μ p g y :=
    le_iSup (fun ρ : Set.Ioi (0 : ℝ) =>
      (∫⁻ s, g (y - s) ^ p ∂ballAverage μ ρ) ^ (1 / p)) r
  calc
    (∫⁻ s, g (y - s) * k s ∂ballAverage μ r) ≤
        (∫⁻ s, g (y - s) ^ p ∂ballAverage μ r) ^ (1 / p) *
          (∫⁻ s, k s ^ q ∂ballAverage μ r) ^ (1 / q) := by
      simpa only [Pi.mul_apply, Function.comp_apply] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r) hpq
          (hg.comp hsub).aemeasurable hk.aemeasurable
    _ ≤ maximal μ p g y * c := mul_le_mul' hr hc
    _ = c * maximal μ p g y := mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hmax ha hb r₁ r₂ c₁ c₂ h₁ h₂ x
  have hsub : Measurable (fun t : E => x - t) := measurable_const.sub measurable_id
  calc
    (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t
        ∂ballAverage μ r₂) ≤
        ∫⁻ t, c₁ * (maximal μ p f (x - t) * b t) ∂ballAverage μ r₂ := by
      apply lintegral_mono
      intro t
      have h := lintegral_translate_mul_le_maximal μ hpq hf ha r₁ h₁ (x - t)
      simpa only [mul_assoc] using
        mul_le_mul' h (show b t ≤ b t from le_rfl)
    _ = c₁ * (∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂) :=
      lintegral_const_mul c₁ ((hmax.comp hsub).mul hb)
    _ ≤ c₁ * (c₂ * maximal μ p (maximal μ p f) x) :=
      mul_le_mul' le_rfl (lintegral_translate_mul_le_maximal μ hpq hmax hb r₂ h₂ x)
    _ = c₁ * c₂ * maximal μ p (maximal μ p f) x := (mul_assoc _ _ _).symm
