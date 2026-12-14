import OMAStatements.S_mo_123280

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_123280.main := by
  intro C D _ _ L R₀ ε h
  choose lift fac using fun X Y f => (h X Y f).exists
  have uniq (X : C) (Y : D) (f : L.obj X ⟶ Y) (g : X ⟶ R₀ Y)
      (hg : L.map g ≫ ε Y = f) : g = lift X Y f :=
    (h X Y f).unique hg (fac X Y f)
  constructor
  · refine ⟨fun Y Z g => lift (R₀ Y) Z (ε Y ≫ g), fun Y Z g => fac _ _ _, ?_⟩
    intro m hm
    funext Y Z g
    exact uniq _ _ _ _ (hm Y Z g)
  · let e : ∀ X Y, (L.obj X ⟶ Y) ≃ (X ⟶ R₀ Y) := fun X Y =>
      { toFun := lift X Y
        invFun := fun g => L.map g ≫ ε Y
        left_inv := fac X Y
        right_inv := fun g => (uniq X Y _ g rfl).symm }
    have he : ∀ X' X Y f g, e X' Y (L.map f ≫ g) = f ≫ e X Y g := by
      intro X' X Y f g
      symm
      apply uniq
      rw [L.map_comp, Category.assoc]
      exact congrArg (fun k => L.map f ≫ k) (fac X Y g)
    refine ⟨Adjunction.rightAdjointOfEquiv e he, Adjunction.adjunctionOfEquivRight e he,
      fun Y => rfl, ?_⟩
    intro Y
    change HEq (L.map (𝟙 (R₀ Y)) ≫ ε Y) (ε Y)
    rw [L.map_id, Category.id_comp]
