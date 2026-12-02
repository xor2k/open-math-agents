import OMAStatements.S_oeis_a357057

open OMA.S_oeis_a357057 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357057.main) := by
  rintro ⟨m, p, hp, _, hblock⟩
  have h₀ : term 1 = p 0 := by
    simpa [blockStart, primeStart] using (hblock 0).1
  -- The second distinct prime starts the next block if the first single run is empty.
  have h₁ : term 3 = p 1 := by
    cases m with
    | zero => simpa [blockStart, primeStart] using (hblock 1).1
    | succ m =>
      simpa [blockStart, primeStart] using (hblock 0).2.2 0 (Nat.zero_lt_succ m)
  have term_one : term 1 = 3 := by rfl
  have term_three : term 3 = 3 := by rfl
  have hlt : p 0 < p 1 := hp (by decide : 0 < 1)
  rw [← h₀, ← h₁, term_one, term_three] at hlt
  exact (lt_irrefl 3) hlt
