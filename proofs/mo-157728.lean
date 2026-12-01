import OMAStatements.S_mo_157728

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_157728.main := by
  intro h
  obtain ⟨c⟩ := h.exists_classifier
  let m : (Join.left PUnit : Join Type Type) ⟶ Join.right PEmpty := Join.edge PUnit PEmpty
  have : Mono m := by
    constructor
    intro Z f g _
    cases Z with
    | left X =>
      apply ((Join.inclLeftFullyFaithful Type Type).homEquiv (X := X) (Y := PUnit)).symm.injective
      exact Limits.Types.isTerminalPUnit.hom_ext _ _
    | right X => exact (Join.false_of_right_to_left f).elim
  have fromEmpty_unique (X : Join Type Type) (f g : Join.right PEmpty ⟶ X) : f = g := by
    cases X with
    | left X => exact (Join.false_of_right_to_left f).elim
    | right X =>
      apply ((Join.inclRightFullyFaithful Type Type).homEquiv (X := PEmpty) (Y := X)).symm.injective
      exact Limits.Types.isInitialPEmpty.hom_ext _ _
  exact Join.false_of_right_to_left
    ((c.isPullback m).lift (𝟙 _) (c.χ₀ _) (fromEmpty_unique _ _ _))
