import OMAStatements.S_mo_435033
import Mathlib

namespace H435033
open MeasureTheory ProbabilityTheory

lemma meas_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
      [IsProbabilityMeasure μ] (π : X → Y) (κ : Kernel Y X) [IsMarkovKernel κ]
      (hπ : Measurable π)
      (hstar : ∀ (f : X → ℂ) (g : Y → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        Integrable g (μ.map π) →
        ∫ x, f x * g (π x) ∂μ = ∫ y, (∫ x, f x ∂(κ y)) * g y ∂(μ.map π)) :
      μ.map (fun x => (π x, x)) = (μ.map π) ⊗ₘ κ := by
  have hρ : Measurable (fun x => (π x, x)) := hπ.prodMk measurable_id
  refine Measure.ext_prod (fun {s t} hs ht => ?_)
  rw [Measure.map_apply hρ (hs.prod ht), Measure.compProd_apply_prod hs ht]
  have h := hstar (fun x => ((t.indicator (1 : X → ℝ) x : ℝ) : ℂ))
    (fun y => ((s.indicator (1 : Y → ℝ) y : ℝ) : ℂ))
    (by fun_prop (disch := exact ht)) ⟨1, fun x => by
      by_cases hx : x ∈ t <;> simp [hx]⟩
    (by
      refine Integrable.ofReal ?_
      exact (integrable_const (1:ℝ)).indicator hs)
  simp only [← Complex.ofReal_mul, integral_complex_ofReal] at h
  have h2 := Complex.ofReal_injective h
  -- LHS
  have hl : ∫ x, t.indicator (1 : X → ℝ) x * s.indicator (1 : Y → ℝ) (π x) ∂μ
      = μ.real ((fun x => (π x, x)) ⁻¹' (s ×ˢ t)) := by
    rw [← integral_indicator_one ((hρ (hs.prod ht)))]
    congr 1; funext x
    by_cases hx : x ∈ t <;> by_cases hy : π x ∈ s <;> simp [hx, hy, Set.indicator]
  have hr : ∀ y, (∫ x, t.indicator (1 : X → ℝ) x ∂(κ y)) * s.indicator (1 : Y → ℝ) y
      = s.indicator (fun y => (κ y).real t) y := by
    intro y
    rw [integral_indicator_one ht]
    by_cases hy : y ∈ s <;> simp [hy]
  simp only [hr] at h2
  rw [hl, integral_indicator hs] at h2
  rw [measureReal_def] at h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h2]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro y
    simp [measureReal_def]
  · refine (integrable_const (1:ℝ)).mono' ((κ.measurable_coe ht).ennreal_toReal).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · exact Filter.Eventually.of_forall (fun y => measureReal_nonneg)


theorem sol :
    ∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
      [IsProbabilityMeasure μ] (π : X → Y) (κ : Kernel Y X) [IsMarkovKernel κ],
      Measurable π →
      (∀ (f : X → ℂ) (g : Y → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        Integrable g (μ.map π) →
        ∫ x, f x * g (π x) ∂μ = ∫ y, (∫ x, f x ∂(κ y)) * g y ∂(μ.map π)) →
      ∀ (f : X → ℂ) (g : Y → ℂ), Integrable f μ → Measurable g → (∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) →
        (∀ᵐ y ∂(μ.map π), Integrable f (κ y)) ∧
        Integrable (fun y => (∫ x, f x ∂(κ y)) * g y) (μ.map π) ∧
        ∫ x, f x * g (π x) ∂μ = ∫ y, (∫ x, f x ∂(κ y)) * g y ∂(μ.map π) := by
  intro X Y _ _ μ _ π κ _ hπ hstar f g hf hg ⟨C, hC⟩
  have hE := meas_eq μ π κ hπ hstar
  have hρ : Measurable (fun x => (π x, x)) := hπ.prodMk measurable_id
  have hsnd : (μ.map (fun x => (π x, x))).map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd hρ]
    exact Measure.map_id
  have hFm : AEStronglyMeasurable (fun p : Y × X => f p.2) (μ.map (fun x => (π x, x))) := by
    have h1 : AEStronglyMeasurable f ((μ.map (fun x => (π x, x))).map Prod.snd) := by
      rw [hsnd]; exact hf.1
    exact h1.comp_measurable measurable_snd
  have hFi : Integrable (fun p : Y × X => f p.2) (μ.map (fun x => (π x, x))) :=
    (integrable_map_measure hFm hρ.aemeasurable).mpr hf
  have hGm : AEStronglyMeasurable (fun p : Y × X => f p.2 * g p.1) (μ.map (fun x => (π x, x))) :=
    hFm.mul (hg.comp measurable_fst).aestronglyMeasurable
  have hGi : Integrable (fun p : Y × X => f p.2 * g p.1) (μ.map (fun x => (π x, x))) := by
    refine (integrable_map_measure hGm hρ.aemeasurable).mpr ?_
    refine Integrable.mul_bdd (c := C) hf ((hg.comp hπ).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun x => hC _)
  rw [hE] at hFi hGi
  refine ⟨?_, ?_, ?_⟩
  · have := ((Measure.integrable_compProd_iff (hE ▸ hFm)).mp hFi).1
    simpa using this
  · have := hGi.integral_compProd
    simpa [integral_mul_const] using this
  · have e1 := integral_map hρ.aemeasurable hGm
    rw [hE, Measure.integral_compProd hGi] at e1
    simp only [integral_mul_const] at e1
    exact e1.symm

end H435033

theorem OMA.solution : type_of% @OMA.S_mo_435033.main := by
  intro X Y _ _ μ _ π κ _
  exact H435033.sol X Y μ π κ
