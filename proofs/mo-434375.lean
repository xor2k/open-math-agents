import OMAStatements.S_mo_434375

open OMA.S_mo_434375

private def regular : OMA.S_mo_434375.Action V V where
  act g x := g + x
  zero_act := zero_add
  add_act := add_assoc

private def diagonalQuotient : OMA.S_mo_434375.Action V V where
  act g x := (g.1 + g.2 + x.1, x.2)
  zero_act x := by simp
  add_act g h x := by
    apply Prod.ext
    · change (g.1 + h.1) + (g.2 + h.2) + x.1 = g.1 + g.2 + (h.1 + h.2 + x.1)
      ac_rfl
    · rfl

private theorem kZeroRank (A : OMA.S_mo_434375.Action V V) :
    Module.finrank ℤ (K0 A) = (basis A).card := by
  rw [Module.finrank_pi, Fintype.card_coe]

theorem OMA.solution : type_of% @OMA.S_mo_434375.main := by
  -- Regular translation has one orbit with trivial stabilizer.
  have hRegular : (basis regular).card = 1 := by decide
  -- The second coordinate labels two orbits, each with the diagonal stabilizer
  -- and its two characters.
  have hQuotient : (basis diagonalQuotient).card = 4 := by decide
  have rankRegular := (kZeroRank regular).trans hRegular
  have rankQuotient := (kZeroRank diagonalQuotient).trans hQuotient
  refine ⟨regular, diagonalQuotient, ⟨Equiv.refl V, ?_⟩,
    ⟨Equiv.prodComm C C, ?_⟩, rankRegular, rankQuotient, ?_⟩
  · intro g x
    apply Prod.ext <;> simp [regular, diagonalQuotient]
  · intro h x
    apply Prod.ext <;> simp [regular, diagonalQuotient]
  · rintro ⟨e⟩
    have hr := e.toIntLinearEquiv.finrank_eq
    rw [rankRegular, rankQuotient] at hr
    exact (by decide : (1 : ℕ) ≠ 4) hr
