import OMAStatements.S_mo_418430
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open OMA.S_mo_418430 Real
open scoped ComplexConjugate

namespace Radial

private lemma orth (n m : ℕ) :
    (∫ t in (0 : ℝ)..(2 * π), Complex.exp (((n : ℂ) - m) * Complex.I * t)) =
      if n = m then ((2 * π : ℝ) : ℂ) else 0 := by
  by_cases h : n = m
  · subst m
    simp [intervalIntegral.integral_const]
  rw [if_neg h]
  have hn : (n : ℂ) ≠ m := by exact_mod_cast h
  rw [integral_exp_mul_complex (mul_ne_zero (sub_ne_zero.mpr hn) Complex.I_ne_zero)]
  rw [show ((n : ℂ) - m) * Complex.I * ((2 * π : ℝ) : ℂ) =
      n * (2 * π * Complex.I) - m * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]
  simp

private lemma pair (c : ℕ → ℂ) (r : ℝ) (n m : ℕ) :
    (∫ t in (0 : ℝ)..(2 * π),
      c n * ((r : ℂ) * Complex.exp (Complex.I * t)) ^ n *
        conj (c m * ((r : ℂ) * Complex.exp (Complex.I * t)) ^ m)) =
    if n = m then ((2 * π * (‖c n‖ ^ 2 * r ^ (2 * n)) : ℝ) : ℂ) else 0 := by
  have e (t : ℝ) :
      c n * ((r : ℂ) * Complex.exp (Complex.I * t)) ^ n *
        conj (c m * ((r : ℂ) * Complex.exp (Complex.I * t)) ^ m) =
      (c n * conj (c m) * (r : ℂ) ^ n * (r : ℂ) ^ m) *
        Complex.exp (((n : ℂ) - m) * Complex.I * t) := by
    simp only [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj,
      map_natCast, Complex.conj_I, mul_pow, ← Complex.exp_nat_mul]
    rw [show ((n : ℂ) - m) * Complex.I * t =
      n * (Complex.I * t) + m * (-Complex.I * t) by ring, Complex.exp_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, orth]
  split
  · subst m
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm 2 n, pow_mul]
    push_cast
    ring
  · simp

private lemma mean (N : ℕ) (c : ℕ → ℂ) (r : ℝ) :
    (1 / (2 * π)) * (∫ t in (0 : ℝ)..(2 * π),
      ‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * t))‖ ^ 2) =
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) := by
  rw [one_div, inv_mul_eq_div, div_eq_iff (by positivity : 2 * π ≠ 0),
    mul_comm _ (2 * π), Finset.mul_sum]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, polyEval,
    map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [pair]
      simp [hn, Complex.normSq_eq_norm_sq]
    · intros
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intros
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end Radial

theorem OMA.solution : type_of% @OMA.S_mo_418430.main := by
  intro N c
  refine ⟨Radial.mean N c, ?_, ?_⟩
  · intro a b ha hab
    rw [Radial.mean, Radial.mean]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (sq_nonneg _)
  · intro r hr hr'
    rw [Radial.mean]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr hr')
