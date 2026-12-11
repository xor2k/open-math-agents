import OMAStatements.S_mo_261601

open OMA.S_mo_261601 in
theorem OMA.solution : type_of% @OMA.S_mo_261601.main := by
  intro τ hτ
  intro a b A B η
  have h : (starRingEnd ℂ) τ - τ ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  simp only [a, b, A, B, pair, wedge, z₁, z₂, diagIntegral, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul]
  simp
  field_simp
  ring
