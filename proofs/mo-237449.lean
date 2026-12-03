import OMAStatements.S_mo_237449
import Mathlib

open OMA.S_mo_237449

lemma poly_mul_eq_one {p q : Polynomial ℂ} (h : p * q = 1) :
    ∃ c : ℂ, algebraMap ℂ (Polynomial ℂ) c = p := by
  have hp : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_mul] at h
    exact zero_ne_one h
  have hq : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at h
    exact zero_ne_one h
  have hdeg : (p * q).natDegree = 0 := by
    rw [h, Polynomial.natDegree_one]
  rw [Polynomial.natDegree_mul hp hq] at hdeg
  have hpdeg : p.natDegree = 0 := by omega
  refine ⟨p.coeff 0, ?_⟩
  have hc : algebraMap ℂ (Polynomial ℂ) (p.coeff 0) = Polynomial.C (p.coeff 0) := by
    first | rfl | simp
  rw [hc]
  exact (Polynomial.eq_C_of_natDegree_eq_zero hpdeg).symm

section
open Polynomial LaurentPolynomial

lemma laurent_unit_not_algebraMap :
    ∃ x y : LaurentPolynomial ℂ,
      x * y = 1 ∧ ∀ c : ℂ, algebraMap ℂ (LaurentPolynomial ℂ) c ≠ x := by
  refine ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), ?_, ?_⟩
  · rw [← LaurentPolynomial.T_add]
    have h0 : (1 : ℤ) + (-1) = 0 := by omega
    rw [h0, LaurentPolynomial.T_zero]
  · intro c hc
    have hc1 : algebraMap ℂ (LaurentPolynomial ℂ) c = LaurentPolynomial.C c := by
      first | rfl | simp
    have h1 : toLaurent (Polynomial.C c) = LaurentPolynomial.C c := by simp
    have h2 : toLaurent (Polynomial.X : Polynomial ℂ) = LaurentPolynomial.T 1 := by simp
    have h3 : toLaurent (Polynomial.C c) = toLaurent (Polynomial.X : Polynomial ℂ) := by
      rw [h1, h2, ← hc1, hc]
    have h4 : Polynomial.C c = Polynomial.X := toLaurent_injective h3
    have h5 := congrArg Polynomial.natDegree h4
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X] at h5
    omega

end

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  intro h
  rcases h with ⟨e⟩
  rcases laurent_unit_not_algebraMap with ⟨x, y, hxy, hx⟩
  have hpq : e.symm x * e.symm y = 1 := by
    rw [← map_mul, hxy, map_one]
  rcases poly_mul_eq_one hpq with ⟨c, hc⟩
  have hc' := congrArg e hc
  rw [e.commutes, e.apply_symm_apply] at hc'
  exact hx c hc'
