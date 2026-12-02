import OMAStatements.S_mo_39872

theorem OMA.solution : type_of% @OMA.S_mo_39872.main := by
  intro R _ _ _
  apply UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr
  intro I hI hprime
  obtain ⟨p, rfl⟩ := IsPrincipalIdealRing.principal I
  have hp : p ≠ 0 := fun h => hI (Ideal.span_singleton_eq_bot.mpr h)
  exact ⟨p, Ideal.mem_span_singleton_self p, (Ideal.span_singleton_prime hp).mp hprime⟩
