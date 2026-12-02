import OMAStatements.S_mo_378279

theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨?_, Nat.sqrt_pos.mpr hx, ?_⟩
  · simp [OMA.S_mo_378279.E]
  · intro q
    unfold OMA.S_mo_378279.E
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
    split_ifs with ha
    · refine Finset.sum_nonneg fun b _ => ?_
      split_ifs <;> positivity
    · exact le_rfl
