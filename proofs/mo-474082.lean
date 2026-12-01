import OMAStatements.S_mo_474082

open OMA.S_mo_474082 in
theorem OMA.solution : type_of% @OMA.S_mo_474082.main := by
  intro a b c _ _
  have covered : ∀ x, Covered a b c x := by
    intro x
    change x.val ∈ Set.Icc a b ∨ x.val ∈ Set.Icc b c
    rcases le_total x.val b with h | h
    · exact Or.inl ⟨x.property.1, h⟩
    · exact Or.inr ⟨h, x.property.2⟩
  have injectiveOfCover (cover : ∀ x, Covered a b c x) (S : Type) :
      RestrictionInjective a b c S := by
    intro f g agree
    exact funext fun x => agree x (cover x)
  exact ⟨fun S _ => injectiveOfCover covered S, ⟨fun _ => covered, injectiveOfCover⟩⟩
