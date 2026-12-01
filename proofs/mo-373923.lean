import OMAStatements.S_mo_373923

/-- The unit ideal of a field has infinite height, while its only prime ideal has height zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373923.main) := by
  intro claim
  obtain ⟨P, hP, hheight, _⟩ := claim ℚ (⊤ : Ideal ℚ) 1 (by simp [Ideal.height_top])
  rw [P.eq_bot_of_prime, Ideal.height_bot] at hheight
  exact zero_ne_one hheight
