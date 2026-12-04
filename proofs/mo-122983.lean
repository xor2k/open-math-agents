import OMAStatements.S_mo_122983

open OMA.S_mo_122983
open MeasureTheory Set

namespace OMA

private lemma weighted_log_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (m : ℝ) :
    x * Real.log (x / m) ≤ x * (-Real.log m) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases h : x = 0
  · simp [h]
  rw [Real.log_div h hm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_nonpos hx.1 hx.2]) hx.1

private lemma entropy_formula (a : ℝ) :
    Real.binEntropy a = a * (-Real.log a) + (1 - a) * (-Real.log (1 - a)) := by
  unfold Real.binEntropy
  simp only [Real.log_inv]

private lemma admissible_bound {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {μ : Measure ℝ} (hμ : Admissible a μ) : mutualInfo μ ≤ Real.binEntropy a := by
  have : IsProbabilityMeasure μ := hμ.1
  have hs : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    exact ae_iff.mpr hμ.2.1
  have hi : Integrable (fun x : ℝ => x) μ := by
    refine (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  have hsub : Integrable (fun x : ℝ => 1 - x) μ := hc.sub hi
  rw [mutualInfo, hμ.2.2, entropy_formula]
  by_cases hk : Integrable (fun x => klBern x a) μ
  · have hb : ∀ᵐ x ∂μ, klBern x a ≤
        x * (-Real.log a) + (1 - x) * (-Real.log (1 - a)) := by
      filter_upwards [hs] with x hx
      exact add_le_add (weighted_log_bound hx a)
        (weighted_log_bound ⟨by linarith [hx.2], by linarith [hx.1]⟩ (1 - a))
    have h₁ : Integrable (fun x : ℝ => x * (-Real.log a)) μ :=
      hi.mul_const _
    have h₂ : Integrable (fun x : ℝ => (1 - x) * (-Real.log (1 - a))) μ :=
      hsub.mul_const _
    calc
      (∫ x, klBern x a ∂μ) ≤
          ∫ x, (x * (-Real.log a) + (1 - x) * (-Real.log (1 - a))) ∂μ :=
        integral_mono_ae hk (h₁.add h₂) hb
      _ = a * (-Real.log a) + (1 - a) * (-Real.log (1 - a)) := by
        rw [integral_add h₁ h₂, integral_mul_const, integral_mul_const, integral_sub hc hi]
        simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        change mean μ * (-Real.log a) + (1 - mean μ) * (-Real.log (1 - a)) = _
        rw [hμ.2.2]
  · rw [integral_undef hk]
    have h0 := Real.log_nonpos ha.1 ha.2
    have h1 := Real.log_nonpos (show 0 ≤ 1 - a by linarith [ha.2])
      (show 1 - a ≤ 1 by linarith [ha.1])
    exact add_nonneg (mul_nonneg ha.1 (neg_nonneg.mpr h0))
      (mul_nonneg (sub_nonneg.mpr ha.2) (neg_nonneg.mpr h1))

private noncomputable def endpointMeasure (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - a) • Measure.dirac 0 + ENNReal.ofReal a • Measure.dirac 1

private lemma endpoint_integral (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) : (∫ x, f x ∂endpointMeasure a) = (1 - a) * f 0 + a * f 1 := by
  have h0 : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac 1) := integrable_dirac (by simp)
  rw [endpointMeasure, integral_add_measure (h0.smul_measure (by simp))
    (h1.smul_measure (by simp)), integral_smul_measure, integral_smul_measure]
  simp [integral_dirac, ENNReal.toReal_ofReal, ha.1, sub_nonneg.mpr ha.2, smul_eq_mul]

private lemma endpoint_admissible (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    Admissible a (endpointMeasure a) := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp [endpointMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ha.2) ha.1]
  · have hs : MeasurableSet ((Icc (0 : ℝ) 1)ᶜ) := isClosed_Icc.measurableSet.compl
    simp [endpointMeasure, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs]
  · unfold mean
    rw [endpoint_integral a ha]
    ring

private lemma endpoint_info (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    mutualInfo (endpointMeasure a) = Real.binEntropy a := by
  rw [mutualInfo, (endpoint_admissible a ha).2.2, endpoint_integral a ha, entropy_formula]
  simp [klBern, one_div, Real.log_inv, add_comm]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_122983.main := by
  intro a ha
  constructor
  · exact ⟨OMA.endpointMeasure a, OMA.endpoint_admissible a ha, OMA.endpoint_info a ha⟩
  · rintro I ⟨μ, hμ, rfl⟩
    exact OMA.admissible_bound ha hμ
