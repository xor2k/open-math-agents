import OMAStatements.S_mo_339061
import Mathlib.Algebra.Polynomial.Derivative

namespace OMA

open MvPolynomial

private noncomputable def collapse : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial ℤ :=
  aeval (fun _ => Polynomial.X)

private lemma eval_one_eq_collapse (P : MvPolynomial ℕ ℤ) :
    eval (fun _ => (1 : ℤ)) P = Polynomial.eval 1 (collapse P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [collapse]
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p k hp =>
    simp [collapse, hp]

private lemma collapse_D (P : MvPolynomial ℕ ℤ) :
    collapse (OMA.S_mo_339061.D P) = Polynomial.X * Polynomial.derivative (collapse P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [collapse]
  | add p q hp hq =>
    simp [map_add, hp, hq, mul_add]
  | mul_X p k hp =>
    have hD : OMA.S_mo_339061.D (p * X k) =
        p • OMA.S_mo_339061.D (X k) + X k • OMA.S_mo_339061.D p :=
      Derivation.leibniz _ p (X k)
    have hDk : OMA.S_mo_339061.D (X k) = X (k + 1) := by
      simp [OMA.S_mo_339061.D]
    rw [hD, hDk]
    simp only [smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul]
    have hXk : collapse (X k) = Polynomial.X := by simp [collapse]
    have hXk1 : collapse (X (k + 1)) = Polynomial.X := by simp [collapse]
    rw [hXk, hXk1, hp, Polynomial.derivative_X]
    ring

private lemma collapse_T (P : MvPolynomial ℕ ℤ) :
    collapse (OMA.S_mo_339061.T P) = Polynomial.X ^ 2 * Polynomial.derivative (collapse P) := by
  rw [OMA.S_mo_339061.T, map_mul, collapse_D]
  have hX0 : collapse (X 0) = Polynomial.X := by simp [collapse]
  rw [hX0]
  ring

private lemma collapse_T_iter (n : ℕ) :
    collapse (OMA.S_mo_339061.T^[n] (X 0)) =
      Polynomial.C (n.factorial : ℤ) * Polynomial.X ^ (n + 1) := by
  induction n with
  | zero =>
    simp [collapse]
  | succ n ih =>
    rw [Function.iterate_succ_apply', collapse_T, ih]
    simp [Nat.factorial_succ]
    ring

end OMA

open OMA

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  intro n
  rw [eval_one_eq_collapse, collapse_T_iter]
  simp
