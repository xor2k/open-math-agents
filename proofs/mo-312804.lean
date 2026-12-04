import OMAStatements.S_mo_312804

open OMA.S_mo_312804
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  intro C _ _ _
  constructor
  · constructor
    · intro X
      refine ⟨⟨⟨Under.homMk X.hom (by simp)⟩, ?_⟩⟩
      intro f
      ext : 1
      simpa using Under.w f
    · intro X
      refine ⟨⟨⟨Under.homMk (terminal.from X.right) (terminal.hom_ext _ _)⟩, ?_⟩⟩
      intro f
      ext : 1
      apply terminal.hom_ext
  · refine ⟨fun X => ?_, ?_⟩
    · refine
        { toFun := fun u => coprod.inr ≫ u.right
          invFun := fun p => Under.homMk (coprod.desc X.hom p) (coprod.inl_desc _ _)
          left_inv := ?_
          right_inv := ?_ }
      · intro u
        ext : 1
        apply coprod.hom_ext
        · exact (coprod.inl_desc _ _).trans (Under.w u).symm
        · exact coprod.inr_desc _ _
      · intro p
        exact coprod.inr_desc _ _
    · intro X Y f u
      exact (Category.assoc _ _ _).symm
