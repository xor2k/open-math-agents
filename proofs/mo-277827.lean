import OMAStatements.S_mo_277827

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  have h1 : (fun x : ℝ => Real.exp (-t * (x ^ 2 + c))) =
      fun x : ℝ => Real.exp (-t * c) * Real.exp (-t * x ^ 2) := by
    ext x
    rw [← Real.exp_add]
    ring_nf
  rw [h1, integral_const_mul, integral_gaussian]
