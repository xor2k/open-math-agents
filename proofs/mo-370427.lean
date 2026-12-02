import OMAStatements.S_mo_370427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    have := Polynomial.sub_dvd_eval_sub x 0 f
    simpa [hx, Polynomial.coeff_zero_eq_eval_zero] using this
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩
