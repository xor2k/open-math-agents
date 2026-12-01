import OMAStatements.S_mo_265601

open MeasureTheory
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_265601.main := by
  let u : ℝ → ℂ := fun x => (↑|x| : ℂ)
  have hu : Continuous u := Complex.continuous_ofReal.comp continuous_abs
  refine ⟨1, Complex.I, u, ?_, hu, ?_, ?_⟩
  · apply top_unique
    intro z _
    have hone : (1 : ℂ) ∈ Submodule.span ℂ ({1, Complex.I} : Set ℂ) :=
      Submodule.subset_span (by simp)
    simpa [smul_eq_mul] using (Submodule.span ℂ ({1, Complex.I} : Set ℂ)).smul_mem z hone
  · intro φ _ _
    have hcancel (z : ℂ) : (1 : ℂ)^2 * z + Complex.I^2 * z = 0 := by
      rw [← add_mul, Complex.I_sq]
      simp
    simp only [hcancel, mul_zero, integral_zero]
  · rintro ⟨v, hv, huv⟩
    have heq : u = v := Measure.eq_of_ae_eq huv hu hv.continuous
    subst v
    have habs : DifferentiableAt ℝ (fun x => (u x).re) 0 :=
      Complex.reCLM.differentiableAt.comp 0 (hv.differentiable (by simp) 0)
    exact not_differentiableAt_abs_zero (by simpa [u] using habs)
