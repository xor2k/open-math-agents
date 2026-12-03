import OMAStatements.S_mo_45610

/-- A nonzero map between simple modules has zero kernel and full image. -/
theorem OMA.solution : type_of% @OMA.S_mo_45610.main := by
  intro R M N _ _ _ _ _ _ _ f
  by_cases h : f = 0
  · exact Or.inr h
  · left
    constructor
    · rcases eq_bot_or_eq_top (LinearMap.ker f) with hker | hker
      · exact LinearMap.ker_eq_bot.mp hker
      · exact (h (LinearMap.ker_eq_top.mp hker)).elim
    · rcases eq_bot_or_eq_top (LinearMap.range f) with hrange | hrange
      · exact (h (LinearMap.range_eq_bot.mp hrange)).elim
      · exact LinearMap.range_eq_top.mp hrange
