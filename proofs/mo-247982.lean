import OMAStatements.S_mo_247982

theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp
  by_cases h : p = 2
  · subst p
    have hfactor : 1 < (3 : ℕ) ∧ 3 < (2 : ℕ) ^ 3 + 1 ∧ 3 ∣ (2 : ℕ) ^ 3 + 1 :=
      by decide
    refine ⟨⟨⟨by decide, 3, hfactor⟩, ?_⟩, ⟨3, hfactor.1, by decide, hfactor.2⟩⟩
    rintro k ⟨hk, d, hd, hlt, hdvd⟩
    change 3 ≤ k
    by_contra! hlt3
    have hprime : (2 ^ k + 1).Prime := by
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl <;> decide
    have heq := (hprime.dvd_iff_eq (by omega : d ≠ 1)).mp hdvd
    omega
  · simp only [if_neg h]
    -- adapted from `mersenne_form` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2.lean
    have hdvd : 2 ∣ p + 1 := (hp.odd_of_ne_two h).add_one.two_dvd
    have hfactor : 1 < (2 : ℕ) ∧ 2 < p ^ 1 + 1 ∧ 2 ∣ p ^ 1 + 1 := by
      rw [pow_one]
      exact ⟨by decide, Nat.lt_succ_of_le hp.two_le, hdvd⟩
    refine ⟨⟨⟨by decide, 2, hfactor⟩, ?_⟩, ⟨2, hfactor.1, by decide, hfactor.2⟩⟩
    intro k hk
    exact hk.1
