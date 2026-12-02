import OMAStatements.S_mo_373147

theorem OMA.solution : type_of% @OMA.S_mo_373147.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · let : NeZero n := ⟨by rintro rfl; simp at hn⟩
    let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
    have htwo : IsUnit (2 : ZMod n) := by
      simpa only [Nat.cast_two] using (ZMod.isUnit_iff_coprime 2 n).2 hn.coprime_two_left
    -- In cyclic coordinates, color a pair by its sum and a vertex by its double.
    refine ⟨fun i => e.symm (e i + e i), fun i j => e.symm (e i + e j), ?_, ?_, ?_, ?_⟩
    · intro i j
      exact congrArg e.symm (add_comm (e i) (e j))
    · intro i j hij h
      apply hij
      apply e.injective
      apply htwo.mul_left_cancel
      simpa only [two_mul] using e.symm.injective h
    · intro i j hij h
      exact hij.symm (e.injective (add_left_cancel (e.symm.injective h)))
    · intro i j l _ _ hjl h
      exact hjl (e.injective (add_left_cancel (e.symm.injective h)))
  · intro k hk
    obtain ⟨cv, _, _, hcv, _, _⟩ := hk
    have hinj : Function.Injective cv := by
      intro i j h
      by_contra hij
      exact hcv i j hij h
    simpa using Fintype.card_le_of_injective cv hinj
