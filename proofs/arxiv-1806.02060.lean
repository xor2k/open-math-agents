import OMAStatements.S_arxiv_1806_02060
import Mathlib

open OMA.S_arxiv_1806_02060
open Polynomial

lemma rising_zero : rising 0 = 1 := by
  rw [rising]

lemma rising_succ (m : ℕ) : rising (m + 1) = rising m * (X + C (m + 1)) := by
  rw [rising]

lemma rising_one : rising 1 = X + 1 := by
  simpa [rising_zero] using rising_succ 0

lemma coeff_rising_one (j : ℕ) : (rising 1).coeff j ≤ 1 := by
  have h1 : (1 : ℕ[X]) = C 1 := by simp
  rw [rising_one, coeff_add, h1, coeff_X, coeff_C]
  split_ifs <;> omega

lemma coeff_mul_X_add_C_zero (p : ℕ[X]) (c : ℕ) :
    (p * (X + C c)).coeff 0 = p.coeff 0 * c := by
  simp [mul_add, coeff_add, coeff_mul_X_zero, coeff_mul_C]

lemma coeff_mul_X_add_C_succ (p : ℕ[X]) (c j : ℕ) :
    (p * (X + C c)).coeff (j + 1) = p.coeff j + p.coeff (j + 1) * c := by
  simp [mul_add, coeff_add, coeff_mul_X, coeff_mul_C]

lemma two_pow_succ (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [pow_add, pow_one, mul_comm]

lemma coeff_rising_le (n : ℕ) :
    ∀ j : ℕ, (rising (n + 1)).coeff j ≤ 2 ^ n * (n + 1).factorial := by
  induction n with
  | zero =>
    intro j
    have h0 : 0 + 1 = 1 := rfl
    have h1 : 2 ^ 0 * (1 : ℕ).factorial = 1 := rfl
    rw [h0, h1]
    exact coeff_rising_one j
  | succ n ih =>
    intro j
    rw [rising_succ (n + 1)]
    cases j with
    | zero =>
      rw [coeff_mul_X_add_C_zero]
      calc (rising (n + 1)).coeff 0 * (n + 1 + 1)
          ≤ (2 ^ n * (n + 1).factorial) * (n + 1 + 1) :=
            Nat.mul_le_mul_right (n + 1 + 1) (ih 0)
        _ ≤ (2 ^ n * (n + 1).factorial) * (n + 1 + 1) +
              (2 ^ n * (n + 1).factorial) * (n + 1 + 1) :=
            Nat.le_add_right _ _
        _ = 2 ^ (n + 1) * (n + 1 + 1).factorial := by
            rw [two_pow_succ, Nat.factorial_succ (n + 1)]
            ring
    | succ j =>
      rw [coeff_mul_X_add_C_succ]
      have hK : 2 ^ n * (n + 1).factorial ≤
          (2 ^ n * (n + 1).factorial) * (n + 1 + 1) := by
        calc 2 ^ n * (n + 1).factorial
            = (2 ^ n * (n + 1).factorial) * 1 := (mul_one _).symm
          _ ≤ (2 ^ n * (n + 1).factorial) * (n + 1 + 1) :=
              Nat.mul_le_mul_left _ (by omega)
      calc (rising (n + 1)).coeff j + (rising (n + 1)).coeff (j + 1) * (n + 1 + 1)
          ≤ 2 ^ n * (n + 1).factorial +
              (2 ^ n * (n + 1).factorial) * (n + 1 + 1) :=
            Nat.add_le_add (ih j) (Nat.mul_le_mul_right (n + 1 + 1) (ih (j + 1)))
        _ ≤ (2 ^ n * (n + 1).factorial) * (n + 1 + 1) +
              (2 ^ n * (n + 1).factorial) * (n + 1 + 1) :=
            Nat.add_le_add hK (Nat.le_refl _)
        _ = 2 ^ (n + 1) * (n + 1 + 1).factorial := by
            rw [two_pow_succ, Nat.factorial_succ (n + 1)]
            ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02060.main := by
  intro m hm j
  cases m with
  | zero => omega
  | succ n =>
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    exact coeff_rising_le n j
