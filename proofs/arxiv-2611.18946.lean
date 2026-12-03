import OMAStatements.S_arxiv_2611_18946

open OMA.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n h i
  have cumulative : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ Finset.range m, flow i (start + k + 1)) =
        charge i start - charge i (start + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hlt : m < n := Nat.lt_of_succ_le hm
      have hstep := h i m hlt
      rw [Finset.sum_range_succ, ih (Nat.le_of_lt hlt)]
      change _ = charge i start - charge i (start + (m + 1))
      rw [← Nat.add_assoc start m 1]
      linarith
  have htotal := cumulative n (Nat.le_refl n)
  refine ⟨htotal, ?_⟩
  intro hterminal
  rw [htotal, hterminal, sub_self]
