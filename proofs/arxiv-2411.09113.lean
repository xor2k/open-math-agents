import OMAStatements.S_arxiv_2411_09113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113.main := by
  intro a b c ha hb hc hm h
  have key : ∀ k : ℕ, ∑ j ∈ Finset.range k, a j ≤ k * b k + c * (k * k) / 2 ∧ a k ≤ b k + c * k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hS : ∑ j ∈ Finset.range k, a j ≤ k * b k + c * (k * k) / 2 := by
        have : ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k, (b k + c * j) :=
          Finset.sum_le_sum fun j hj =>
            le_trans (ih j (Finset.mem_range.1 hj)).2 (by
              have := hm (Finset.mem_range.1 hj).le
              linarith)
        refine this.trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ∑ j ∈ Finset.range k, (j : ℝ) ≤ k * k / 2 := by
          have h2 : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) ≤ n * n / 2 := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn => rw [Finset.sum_range_succ]; push_cast; nlinarith
          exact h2 k
        nlinarith
      refine ⟨hS, ?_⟩
      have hk := h k
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have : a k ^ 2 ≤ (b k + c * k) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hS hc
        nlinarith [mul_nonneg hc hk0, mul_nonneg (mul_nonneg hc hc) (mul_nonneg hk0 hk0), mul_nonneg (mul_nonneg hc hk0) (hb k)]
      exact le_of_sq_le_sq this (by have := hb k; positivity)
  exact fun k => (key k).2
