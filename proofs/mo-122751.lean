import OMAStatements.S_mo_122751

theorem OMA.solution : type_of% @OMA.S_mo_122751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A B _ _ _ _ _ f g h hA
    have hz (b : B) : b = 0 := by
      obtain ⟨a, rfl⟩ := (h b).mp (Subsingleton.elim _ _)
      rw [Subsingleton.elim a 0, map_zero]
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro k A B _ _ _ _ _ f g h hA
    have he : Function.Exact f g.rangeRestrict := by
      intro b
      rw [← h b]
      exact Subtype.ext_iff
    have hB : FiniteDimensional k B :=
      Module.Finite.of_exact he (LinearMap.range_eq_top.mp g.range_rangeRestrict)
    refine ⟨hB, ?_⟩
    rw [← g.finrank_range_add_finrank_ker, h.linearMap_ker_eq, two_mul]
    exact Nat.add_le_add (Submodule.finrank_le _) (LinearMap.finrank_range_le f)
  · intro k A B _ _ _ _ _ f g h hf hg
    obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
    exact ⟨(h.splitSurjectiveEquiv hf ⟨s, hs⟩).1⟩
