import OMAStatements.S_mo_304469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hφ f
  have h1 : ∫ x, f (φ x) ∂μ = ∫ x, f x ∂ν := by
    exact hφ.integral_comp' f
  have h2 : μ Set.univ = ν Set.univ := by
    simpa [Set.preimage_univ] using hφ.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [h1, h2]
