import OMAStatements.S_mo_290917

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro hK k
    convert (Functor.homEquivOfIsLeftKanExtension h η k).bijective using 1
    funext β
    ext a
    simp [Functor.homEquivOfIsLeftKanExtension_apply_app]
  · intro H
    refine ⟨⟨IsInitial.ofUniqueHom (fun Y => StructuredArrow.homMk ((H Y.right).2 Y.hom).choose
      ((H Y.right).2 Y.hom).choose_spec) ?_⟩⟩
    intro Y m
    ext1
    apply (H Y.right).1
    have h1 := ((H Y.right).2 Y.hom).choose_spec
    have h2 := StructuredArrow.w m
    simp only [StructuredArrow.homMk_right]
    exact h2.trans h1.symm
