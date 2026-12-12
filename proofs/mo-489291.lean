import OMAStatements.S_mo_489291

theorem OMA.solution : type_of% @OMA.S_mo_489291.main := by
  intro α f
  refine ⟨fun x => le_refl (f x), fun _ _ _ h k => le_trans h k,
    fun x y => le_total (f x) (f y), InvImage.wf f wellFounded_lt,
    fun _ _ => lt_iff_le_not_ge, ?_⟩
  constructor
  · intro h x y e
    exact h x y e.le e.ge
  · intro h x y hxy hyx
    exact h (le_antisymm hxy hyx)
