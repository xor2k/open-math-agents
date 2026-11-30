import OMAStatements.S_mo_360365
import Mathlib

namespace OMA.S_mo_360365.Aux
open Matrix OMA.S_mo_360365

lemma lap3 (a b c : ℝ) :
    laplace !![0, a, b; a, 0, c; b, c, 0] = !![a + b, -a, -b; -a, a + c, -c; -b, -c, b + c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplace, Fin.sum_univ_succ]

lemma part1 (n : ℕ) (S : Type*) [Fintype S] (A : S → Mat n) (w : S → ℝ) (p : ℝ)
    (h : ∀ i j, (∑ s, w s * A s i j) = if i = j then 0 else p) :
    (∑ s, w s • laplace (A s)) = p • ((n : ℝ) • (1 : Mat n) - ones n) := by
  ext i j
  have hrow : (∑ s, w s * ∑ k, A s i k) = ((n : ℝ) - 1) * p := by
    calc (∑ s, w s * ∑ k, A s i k) = ∑ k, ∑ s, w s * A s i k := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ k : Fin n, (if i = k then 0 else p) := by simp_rw [h]
      _ = ((n : ℝ) - 1) * p := by
          have : ∀ k : Fin n, (if i = k then (0:ℝ) else p) = p - if i = k then p else 0 := by
            intro k; split_ifs <;> simp
          simp_rw [this]
          simp [Finset.sum_sub_distrib]
          ring
  have hsum : ∀ s, (w s • laplace (A s)) i j =
      (if i = j then w s * ∑ k, A s i k else 0) - w s * A s i j := by
    intro s
    simp [laplace, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, mul_sub]
  rw [Matrix.sum_apply]
  simp_rw [hsum, Finset.sum_sub_distrib, h]
  by_cases hij : i = j
  · subst hij
    simp [ones, hrow]
    ring
  · simp [hij, ones]

lemma pexp (p : ℝ) : (∑ e : Edges, weight p e • laplace (adjThree e)) =
    p • ((3 : ℝ) • (1 : Mat 3) - ones 3) := by
  apply part1
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type, weight, adjThree, edge] <;> ring_nf

end OMA.S_mo_360365.Aux

open Matrix OMA.S_mo_360365 OMA.S_mo_360365.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_360365.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro e t
    obtain ⟨a, b, c⟩ := e
    have : adjThree (a, b, c) = !![0, edge a, edge b; edge a, 0, edge c; edge b, edge c, 0] := rfl
    rw [this, lap3]
    cases a <;> cases b <;> cases c <;>
      simp [middle, largest, count, edge, Matrix.det_fin_three] <;> ring_nf
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · simp [Fintype.sum_prod_type, weight, middle, count]; ring
    · simp [Fintype.sum_prod_type, weight, largest, count]; ring
    · intro t
      rw [pexp]
      simp [Matrix.det_fin_three, ones]
      ring
