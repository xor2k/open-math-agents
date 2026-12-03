import OMAStatements.S_mo_243647

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  constructor
  · intro C _ R B l r _
    constructor
    · intro h
      exact h (pullback r l) (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hzl, hzr⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hzl, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hzr, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨s, hs⟩ := h (a, b)
      rcases s with x | x
      · left
        exact ⟨x, congrArg Prod.fst hs, congrArg Prod.snd hs⟩
      · right
        exact ⟨x, congrArg Prod.snd hs, congrArg Prod.fst hs⟩
    · intro h ⟨a, b⟩
      rcases h a b with ⟨x, hxl, hxr⟩ | ⟨x, hxl, hxr⟩
      · exact ⟨Sum.inl x, Prod.ext hxl hxr⟩
      · exact ⟨Sum.inr x, Prod.ext hxr hxl⟩
