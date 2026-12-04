import OMAStatements.S_mo_471372

open OMA.S_mo_471372
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_471372.main := by
  intro C _ _ _ _ _ q hq
  letI : ∀ X, HasCokernel (q X) := hq
  have natural (X Y : C) (f : X ⟶ Y) :
      q X ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ q Y := by
    dsimp only [q]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, BraidedCategory.braiding_naturality]
  have killed (X Y : C) (f : X ⟶ Y) :
      q X ≫ ((f ⊗ₘ f) ≫ cokernel.π (q Y)) = 0 := by
    rw [← Category.assoc, natural X Y f, Category.assoc, cokernel.condition,
      comp_zero]
  let F : C ⥤ C :=
    { obj := fun X => cokernel (q X)
      map := fun {X Y} f => cokernel.desc (q X) ((f ⊗ₘ f) ≫ cokernel.π (q Y))
        (killed X Y f)
      map_id := by
        intro X
        apply (cancel_epi (cokernel.π (q X))).1
        simp
      map_comp := by
        intro X Y Z f g
        apply (cancel_epi (cokernel.π (q X))).1
        simp only [cokernel.π_desc, ← Category.assoc]
        rw [Category.assoc (f ⊗ₘ f), cokernel.π_desc, ← Category.assoc,
          tensorHom_comp_tensorHom] }
  refine ⟨F, (fun X => cokernel.π (q X)), (fun X => cokernel.condition (q X)), ?_, ?_⟩
  · intro X
    exact ⟨cokernelIsCokernel (q X)⟩
  · intro X Y f
    exact (cokernel.π_desc (q X) ((f ⊗ₘ f) ≫ cokernel.π (q Y)) (killed X Y f)).symm
