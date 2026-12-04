import OMAStatements.S_arxiv_2306_07039
import Mathlib

open OMA.S_arxiv_2306_07039
open Finset

namespace OMA.S_arxiv_2306_07039

def linearSum (n : ℕ) : ℕ :=
  ∑ i ∈ range n, (i + 1)

def offDiagonalSum (n : ℕ) : ℕ :=
  ∑ i ∈ range n, (i + 1) * (n - (i + 1))

lemma linearSum_succ (n : ℕ) :
    linearSum (n + 1) = linearSum n + (n + 1) := by
  simp only [linearSum, sum_range_succ]

lemma offDiagonalSum_succ (n : ℕ) :
    offDiagonalSum (n + 1) = offDiagonalSum n + linearSum n := by
  unfold offDiagonalSum linearSum
  rw [sum_range_succ]
  simp only [Nat.sub_self, mul_zero, add_zero]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : i < n := mem_range.mp hi
  have hs : n + 1 - (i + 1) = (n - (i + 1)) + 1 := by omega
  rw [hs, mul_add, mul_one]

lemma twice_linearSum (n : ℕ) : 2 * linearSum n = n * (n + 1) := by
  induction n with
  | zero => simp [linearSum]
  | succ n ih =>
      rw [linearSum_succ, mul_add, ih]
      ring

lemma six_mul_total (n : ℕ) :
    6 * (offDiagonalSum n + offDiagonalSum n + linearSum n) =
      n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [linearSum, offDiagonalSum]
  | succ n ih =>
      rw [offDiagonalSum_succ, linearSum_succ]
      calc
        _ = 6 * (offDiagonalSum n + offDiagonalSum n + linearSum n) +
            6 * (2 * linearSum n) + 6 * (n + 1) := by ring
        _ = _ := by
          rw [ih, twice_linearSum]
          ring

end OMA.S_arxiv_2306_07039

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07039.main := by
  intro n q
  change q ^ offDiagonalSum n * q ^ offDiagonalSum n * q ^ linearSum n = _
  rw [← pow_add, ← pow_add, ← six_mul_total n]
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
