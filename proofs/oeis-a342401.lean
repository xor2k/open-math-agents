import OMAStatements.S_oeis_a342401

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342401.main) := by
  intro h
  have hzero : (0 : ℕ) ∈ {k : ℕ | OMA.S_oeis_a342401.han k ∧ k ≠ 3 ∧ k ≠ 10} := by
    change OMA.S_oeis_a342401.han 0 ∧ (0 : ℕ) ≠ 3 ∧ (0 : ℕ) ≠ 10
    refine ⟨?_, by decide, by decide⟩
    intro m _ hm
    exact (Nat.not_lt_zero m hm).elim
  rw [← h] at hzero
  exact (Nat.not_succ_le_zero 0) hzero.1
