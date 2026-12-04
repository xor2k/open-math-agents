import OMAStatements.S_mo_263922

open OMA.S_mo_263922
open MeasureTheory ProbabilityTheory

lemma OMA.sphere_centered_subgaussian {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (f : α → ℝ) (hf : Measurable f)
    (hbound : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(ProbabilityTheory.cond ν Set.univ))
      1 (ProbabilityTheory.cond ν Set.univ) := by
  let μ := ProbabilityTheory.cond ν Set.univ
  change HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂μ) 1 μ
  have hμ : μ = (ν Set.univ)⁻¹ • ν := by
    simp [μ, ProbabilityTheory.cond]
  by_cases h : ν Set.univ = 0 ∨ ν Set.univ = ⊤
  · have hz : μ = 0 := by
      rcases h with h | h <;> simp [hμ, h, Measure.measure_univ_eq_zero.mp]
    rw [hz]
    constructor <;> simp [mgf, Real.exp_nonneg]
  · push Not at h
    have : IsProbabilityMeasure μ := ⟨by
      rw [hμ]
      simp [ENNReal.inv_mul_cancel, h.1, h.2]⟩
    have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) = 1 := by
      norm_num [show (1 : ℝ) - -1 = 2 by norm_num]
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (Filter.Eventually.of_forall hbound)

theorem OMA.solution : type_of% @OMA.S_mo_263922.main := by
  intro d hd u hu
  apply OMA.sphere_centered_subgaussian
  · exact (continuous_subtype_val.inner continuous_const).measurable
  · intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      rw [← dist_zero_right]
      exact x.property
    have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin d)) u
    rw [hx, hu, mul_one] at h
    exact abs_le.mp h
