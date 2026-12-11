import OMAStatements.S_mo_409364

open MeasureTheory Set ProbabilityTheory
open OMA.S_mo_409364

namespace OMA.ForwardEquation

private theorem integral_law {α : ℝ → ℝ} {p : ℝ → ℝ → ℝ} {s : ℝ}
    (hα : 0 ≤ α s) (hp : Measurable (p s)) (hp₀ : ∀ x > 0, 0 ≤ p s x)
    {g : ℝ → ℝ} (hg : Integrable g (law α p s)) :
    (∫ x, g x ∂law α p s) = α s * g 0 + ∫ x in Ioi 0, p s x * g x := by
  unfold law at hg ⊢
  obtain ⟨h₁, h₂⟩ := integrable_add_measure.mp hg
  rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hα,
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal (by simp)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (hp₀ x hx)]
  rfl

end OMA.ForwardEquation

open OMA.ForwardEquation

theorem OMA.solution : type_of% @OMA.S_mo_409364.main := by
  intro Ω m P hP F X a b p α ha hb _ hX hp hp₀ hα hα₀ hlaw hmart t ht f hf hc hint
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf : Continuous (deriv (deriv f)) :=
    (hf.deriv' : ContDiff ℝ 1 (deriv f)).continuous_deriv_one
  have hgen : ∀ s, Measurable (gen a b f s) := by
    intro s
    have has : Continuous (a s) := ha.comp (continuous_const.prodMk continuous_id)
    have hbs : Continuous (b s) := hb.comp (continuous_const.prodMk continuous_id)
    unfold gen
    exact Measurable.ite measurableSet_Ioi
      (((hbs.mul hdf).add (((has.pow 2).div_const 2).mul hddf)).measurable)
      measurable_const
  have hflaw (s : ℝ) (hs : 0 ≤ s) : Integrable f (P.map (X s)) := by
    have : IsProbabilityMeasure (P.map (X s)) :=
      Measure.isProbabilityMeasure_map (hX s hs).aemeasurable
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
    exact (integrable_const C).mono' hf.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have hfmarg (s : ℝ) (hs : 0 ≤ s) :
      (∫ ω, f (X s ω) ∂P) = α s * f 0 + ∫ x in Ioi 0, p s x * f x := by
    rw [← integral_map (hX s hs).aemeasurable hf.continuous.aestronglyMeasurable,
      hlaw s hs]
    apply integral_law (hα s hs) (hp s hs) (hp₀ s hs)
    rw [← hlaw s hs]
    exact hflaw s hs
  have hfi : Integrable (fun ω => f (X t ω)) P :=
    (hflaw t ht).comp_measurable (hX t ht)
  have hmartf := hmart f hf hc
  have hmean :
      (∫ ω, f (X t ω) - (∫ s in Ioc 0 t, gen a b f s (X s ω)) ∂P) =
        ∫ ω, f (X 0 ω) ∂P := by
    simpa using
      ((integral_condExp (F.le 0)).symm.trans
        (integral_congr_ae (hmartf.condExp_ae_eq ht)))
  rw [integral_sub hfi hint.integral_prod_right] at hmean
  have hFub :
      (∫ ω, (∫ s in Ioc 0 t, gen a b f s (X s ω)) ∂P) =
        ∫ s in Ioc 0 t, ∫ ω, gen a b f s (X s ω) ∂P := by
    exact integral_integral_swap hint.swap
  have hinner :
      (∫ s in Ioc 0 t, ∫ ω, gen a b f s (X s ω) ∂P) =
        ∫ s in Ioc 0 t, ∫ x in Ioi 0,
          p s x * (b s x * deriv f x + a s x ^ 2 / 2 * deriv (deriv f) x) := by
    apply integral_congr_ae
    filter_upwards [hint.prod_right_ae,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hsi hs
    have hs₀ : 0 ≤ s := hs.1.le
    have hg : Integrable (gen a b f s) (law α p s) := by
      rw [← hlaw s hs₀]
      exact (integrable_map_measure (hgen s).aestronglyMeasurable
        (hX s hs₀).aemeasurable).mpr hsi
    rw [← integral_map (hX s hs₀).aemeasurable (hgen s).aestronglyMeasurable,
      hlaw s hs₀, integral_law (hα s hs₀) (hp s hs₀) (hp₀ s hs₀) hg]
    simp only [gen, lt_irrefl, if_false, mul_zero, zero_add]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    rw [if_pos (show 0 < x from hx)]
  rw [hfmarg t ht, hfmarg 0 le_rfl, hα₀, zero_mul, zero_add, hFub, hinner] at hmean
  linarith
