import OMAStatements.S_mo_364814
import Mathlib

open OMA.S_mo_364814

lemma coeff_step_eq_zero (c : Polynomial ℂ) (p : Polynomial (Polynomial ℂ)) (k n : ℕ)
    (hp : p.natDegree ≤ k) (hn : k < n + 1) :
    (Polynomial.C c * Polynomial.derivative p).coeff n = 0 := by
  have h0 : p.coeff (n + 1) = 0 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp (n + 1) hn
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, h0]
  simp

lemma iter_deriv_eq_zero (c : Polynomial ℂ) :
    ∀ (k : ℕ) (p : Polynomial (Polynomial ℂ)),
      p.natDegree ≤ k →
      (fun x : Polynomial (Polynomial ℂ) => Polynomial.C c * Polynomial.derivative x)^[k + 1] p = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    change Polynomial.C c * Polynomial.derivative p = 0
    apply Polynomial.ext
    intro n
    rw [coeff_step_eq_zero c p 0 n hp (by omega), Polynomial.coeff_zero]
  | succ k ih =>
    intro p hp
    change (fun x : Polynomial (Polynomial ℂ) =>
      Polynomial.C c * Polynomial.derivative x)^[k + 1]
        (Polynomial.C c * Polynomial.derivative p) = 0
    apply ih
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
      coeff_step_eq_zero c p (k + 1) n hp (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  exact ⟨p.natDegree + 1, iter_deriv_eq_zero c p.natDegree p le_rfl⟩
