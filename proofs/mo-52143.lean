import OMAStatements.S_mo_52143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2
  have hd : d₁ + d₂ ≠ 0 := by linarith
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y h => ?_⟩
  · have := ((((hasDerivAt_id' x).pow 2).add_const (y^2)).sub_const 1).const_mul c |>.div_const (2*(d₁+d₂))
    exact this.congr_deriv (by field_simp; ring)
  · have := ((((hasDerivAt_id' y).pow 2).const_add (x^2)).sub_const 1).const_mul c |>.div_const (2*(d₁+d₂))
    exact this.congr_deriv (by field_simp; ring)
  · field_simp
  · exact (((hasDerivAt_id' x).const_mul c).div_const (d₁+d₂)).congr_deriv (by ring)
  · exact (((hasDerivAt_id' y).const_mul c).div_const (d₁+d₂)).congr_deriv (by ring)
  · simp only; rw [h]; simp
