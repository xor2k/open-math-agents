import OMAStatements.S_mo_252352
import Mathlib

open Polynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hp : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_neg, map_one]; ring
  have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 * 1 := by
    rw [hp, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  obtain ⟨q, -, -, hq⟩ := h 1 (X ^ 2 - 1) one_pos hdeg (by simp) (by
    rw [hdeg, hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]; simp)
  have := congrArg (eval 0) hq
  simp [eval_comp] at this
  nlinarith [sq_nonneg (q.eval 0)]
