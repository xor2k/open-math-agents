import OMAStatements.S_arxiv_2307_06069
import Mathlib

open OMA.S_arxiv_2307_06069

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06069.main := by
  intro m
  induction m with
  | zero =>
    change (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ 0 *
      !![0, 2; -1 / 2, 0] = !![-((0 : ℕ) : ℂ), 2; -1 / 2, 0]
    rw [pow_zero, one_mul, Nat.cast_zero, neg_zero]
  | succ m ih =>
    calc
      (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ (m + 1) * !![0, 2; -1 / 2, 0] =
          (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ (1 + m) * !![0, 2; -1 / 2, 0] := by
        rw [Nat.add_comm m 1]
      _ = ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
            (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ m) * !![0, 2; -1 / 2, 0] := by
        rw [pow_add, pow_one]
      _ = (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
            ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ m * !![0, 2; -1 / 2, 0]) := by
        rw [mul_assoc]
      _ = (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![-(m : ℂ), 2; -1 / 2, 0] := by
        rw [ih]
      _ = !![-((m + 1 : ℕ) : ℂ), 2; -1 / 2, 0] := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          (try norm_num) <;>
          ring
