import OMAStatements.S_mo_121495
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_121495.main := by
  intro d hd
  have base : IsGaussianProcess (fun (_ : Fin d → ℝ) (w : ℝ) => w) (gaussianReal 0 1) := by
    refine ⟨fun I => ?_⟩
    have : HasGaussianLaw (fun w : ℝ => w) (gaussianReal 0 1) := ⟨by rw [Measure.map_id']; infer_instance⟩
    have h2 := this.map (ContinuousLinearMap.pi (fun _ : I => ContinuousLinearMap.id ℝ ℝ))
    exact h2
  refine ⟨ℝ, inferInstance, gaussianReal 0 1,
    fun x w => expNegInvGlue (x ⟨0, hd⟩) • w, inferInstance, base.smul _ , ?_⟩
  have hne : ∀ᵐ w ∂(gaussianReal 0 1), w ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [ae_iff]; simp
  filter_upwards [hne] with w hw
  refine ⟨?_, ?_⟩
  · exact (expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ (⟨0, hd⟩ : Fin d))).smul contDiff_const
  · intro h
    apply expNegInvGlue.not_analyticAt_zero
    let e : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) ⟨0, hd⟩
    have h1 := (h (e 0)) (Set.mem_univ _)
    have h2 : AnalyticAt ℝ (fun x : Fin d → ℝ => w⁻¹ • (expNegInvGlue (x ⟨0, hd⟩) • w)) (e 0) :=
      by simpa [Pi.smul_def] using h1.const_smul (c := w⁻¹)
    have h3 := h2.comp_of_eq (e.analyticAt 0) rfl
    have h4 : expNegInvGlue = (fun x : Fin d → ℝ => w⁻¹ • expNegInvGlue (x ⟨0, hd⟩) • w) ∘ e := by
      ext s
      simp [e]
      field_simp
    rw [h4]; exact h3
