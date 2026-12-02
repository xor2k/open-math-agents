import OMAStatements.S_mo_420574

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_420574.main := by
  intro α _ μ ν _ _ h
  exact Measure.withDensity_rnDeriv_eq μ ν h
