import OMAStatements.S_mo_248893

open OMA.S_mo_248893

theorem OMA.solution : type_of% @OMA.S_mo_248893.main := by
  intro F G B _ _ _ i p hi hp h k
  let j : F →* p.ker := i.codRestrict p.ker h
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      exact hi (congrArg Subtype.val he)
    · intro g
      obtain ⟨x, hx⟩ := k g.val g.property
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨MulEquiv.ofBijective j hj, fun _ => rfl,
    QuotientGroup.quotientKerEquivOfSurjective p hp, fun _ => rfl⟩
