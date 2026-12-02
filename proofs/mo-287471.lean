import OMAStatements.S_mo_287471
import Mathlib

open Polynomial ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_287471.main := by
  intro n hn
  refine ⟨1, fun _ => X ^ 2 + 1, ?_, ?_, ?_⟩
  · intro t
    simpa using (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef)
  · intro t
    have : ((Matrix.diagonal fun _ : Fin n => (X ^ 2 + 1 : ℂ[X])).map (Polynomial.eval (t : ℂ)))
        = Matrix.diagonal (fun _ : Fin n => ((t : ℂ) ^ 2 + 1)) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [this, Matrix.posDef_diagonal_iff]
    intro i
    have : ((t : ℂ) ^ 2 + 1) = ((t ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact_mod_cast (by positivity : (0:ℝ) < t ^ 2 + 1)
  · rintro ⟨U, hU⟩
    have h := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    have hu : IsUnit ((X ^ 2 + 1 : ℂ[X]) ^ n) := by
      refine IsUnit.of_mul_eq_one ((Matrix.det U) *
        (Matrix.det (U.map (Polynomial.map (starRingEnd ℂ))).transpose)) ?_
      linear_combination -h
    have hu2 : IsUnit (X ^ 2 + 1 : ℂ[X]) := (isUnit_pow_iff hn.ne').mp hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have h2 : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by
      simpa using natDegree_X_pow_add_C (n := 2) (r := (1:ℂ))
    rw [h2] at this
    omega
