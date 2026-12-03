import OMAStatements.S_mo_235975

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨⟨?_, ?_⟩, fun ha => mul_div_cancel₀ b ha⟩
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, div_ne_zero hb ha, ?_⟩
    intro h
    exact hab ((div_eq_one_iff_eq ha).mp h).symm
  · rintro ⟨ha, hba, h1⟩
    refine ⟨ha, ?_, ?_⟩
    · intro hb
      apply hba
      simp [hb]
    · intro hab
      apply h1
      rw [← hab, div_self ha]
