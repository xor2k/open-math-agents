import OMAStatements.S_mo_327199

open OMA.S_mo_327199

theorem OMA.solution : type_of% @OMA.S_mo_327199.main := by
  intro f hf hfnz
  constructor
  · intro h
    have hderiv : ∀ x : ℝ, deriv f x = 0 := by
      intro x
      have hx := h (fun _ => 1) (differentiable_const 1) (fun _ => one_ne_zero) x
      simp only [mul_one, deriv_const, zero_div] at hx
      have h2f : (2 : ℝ) * f x ≠ 0 := mul_ne_zero two_ne_zero (hfnz x)
      exact (div_eq_zero_iff.mp hx).resolve_right h2f
    exact ⟨f 0, hfnz 0, fun x => is_const_of_deriv_eq_zero hf hderiv x 0⟩
  · rintro ⟨c, hc, hfc⟩ g hg hgnz x
    simp only [hfc]
    rw [deriv_const_mul c (hg x)]
    have hgx : g x ≠ 0 := hgnz x
    field_simp [hc, hgx]
