import OMAStatements.S_oeis_a264155

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264155.main) := by
  intro h
  obtain ⟨m, hm⟩ := h.1 2 (by decide)
  have hleast := hm.1.2
  have hsq : (∑ d ∈ m.divisors, d) ^ 2 ∣ m := hleast.1.2
  have hone : 1 ∈ {k : ℕ | 0 < k ∧ (∑ d ∈ m.divisors, d) ^ k ∣ m} := by
    refine ⟨by decide, ?_⟩
    rw [pow_one]
    rw [pow_two] at hsq
    exact (dvd_mul_right _ _).trans hsq
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hleast.2 hone)
