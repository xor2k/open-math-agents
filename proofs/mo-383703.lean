import OMAStatements.S_mo_383703

/- Two-step filtration argument for Lefschetz restriction on K-groups. A map bijective on a filtered subgroup and its quotient is bijective on the total group. The formulation uses coset representatives and assumes the graded comparisons, without proving a geometric range. -/
theorem OMA.solution : type_of% @OMA.S_mo_383703.main := by
  intro A B _ _ U V f hi hs qi qs
  constructor
  · intro x y h
    have hz : f (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hi _ (qi _ (by rw [hz]; exact V.zero_mem)) hz)
  · intro b
    obtain ⟨a, ha⟩ := qs b
    obtain ⟨u, _, hu⟩ := hs _ ha
    exact ⟨u + a, by rw [map_add, hu, sub_add_cancel]⟩
