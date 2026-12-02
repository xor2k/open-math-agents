import OMAStatements.S_mo_172071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  unfold OMA.S_mo_172071.P OMA.S_mo_172071.Q
  have hd : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).degree = 2 := by
    compute_degree!
  refine ⟨by simp, by simp, Polynomial.monic_X_sub_C (1 : ℚ), by simp, by simp [Polynomial.coeff_one], ?_⟩
  rw [Polynomial.discr_of_degree_eq_two hd]
  simp [Polynomial.coeff_X, Polynomial.coeff_one]
