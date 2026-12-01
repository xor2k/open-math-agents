import OMAStatements.S_arxiv_2102_13069

open OMA.S_arxiv_2102_13069
open scoped BigOperators

private theorem pairCount_eq_sum {m n : ℕ} (κ : ℝ) (A : SignMatrix m n → Prop)
    [DecidablePred A] :
    (pairCount κ A : ℝ) = ∑ G, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  have h : pairCount κ A = ∑ G, if A G then partitionCount κ G else 0 := by
    simp only [pairCount, Finset.card_eq_sum_ones, Finset.sum_filter,
      ← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hA : A G
    · simp only [partitionCount, Finset.card_eq_sum_ones, Finset.sum_filter, hA, true_and,
        if_true]
    · simp [hA]
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using congrArg (fun k : ℕ => (k : ℝ)) h

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  have hcard : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hall : (pairCount κ (fun _ : SignMatrix m n => True) : ℝ) =
      ∑ G : SignMatrix m n, (partitionCount κ G : ℝ) := by
    simpa only [if_true] using pairCount_eq_sum κ (fun _ : SignMatrix m n => True)
  rw [pairCount_eq_sum κ A, hall]
  unfold uniformMean
  rw [div_div_div_cancel_right₀ hcard]
