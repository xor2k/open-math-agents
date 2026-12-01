import OMAStatements.S_mo_112013

open CategoryTheory

/-- Theo Johnson-Freyd's projection analogy (MathOverflow 112040) gives the fixed-object
criterion: the composite acts as the identity up to isomorphism on the essential image. -/
theorem OMA.solution : type_of% @OMA.S_mo_112013.main := by
  intro C D _ _ F G e
  refine ⟨?_, ?_⟩
  · intro X Y ⟨i⟩
    exact ⟨(e.app X).symm.trans ((G.mapIso i).trans (e.app Y))⟩
  · have image_iff (Z : D) : (∃ X : C, Nonempty (F.obj X ≅ Z)) ↔
        Nonempty ((G ⋙ F).obj Z ≅ Z) := by
      constructor
      · rintro ⟨X, ⟨i⟩⟩
        exact ⟨((G ⋙ F).mapIso i.symm).trans ((F.mapIso (e.app X)).trans i)⟩
      · intro h
        exact ⟨G.obj Z, h⟩
    exact ⟨image_iff, fun Z => not_congr (image_iff Z)⟩
