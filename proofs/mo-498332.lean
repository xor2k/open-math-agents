import OMAStatements.S_mo_498332

open CategoryTheory CategoryTheory.Limits

private def counitTerminal {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (Y : D) :
    IsTerminal (CostructuredArrow.mk (adj.counit.app Y) : CostructuredArrow L Y) := by
  let factor (A : CostructuredArrow L Y) : A ⟶ CostructuredArrow.mk (adj.counit.app Y) :=
    CostructuredArrow.homMk (adj.homEquiv A.left Y A.hom) (by
      change L.map (adj.homEquiv A.left Y A.hom) ≫ adj.counit.app Y = A.hom
      simpa only [adj.homEquiv_counit] using (adj.homEquiv A.left Y).symm_apply_apply A.hom)
  refine IsTerminal.ofUniqueHom factor ?_
  intro A g
  apply CostructuredArrow.hom_ext
  change g.left = adj.homEquiv A.left Y A.hom
  apply (adj.homEquiv A.left Y).symm.injective
  rw [Equiv.symm_apply_apply, adj.homEquiv_counit]
  exact CostructuredArrow.w g

theorem OMA.solution : type_of% @OMA.S_mo_498332.main := by
  intro C D _ _ hC _ L
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h Y
    obtain ⟨R, ⟨adj⟩⟩ := h.exists_rightAdjoint
    exact (counitTerminal adj Y).hasTerminal
  · intro h
    let T (Y : D) : CostructuredArrow L Y :=
      letI := h Y
      ⊤_ (CostructuredArrow L Y)
    let universal (Y : D) : CostructuredArrow.IsUniversal (T Y) :=
      letI := h Y
      terminalIsTerminal
    let lift {X : C} {Y : D} (f : L.obj X ⟶ Y) : X ⟶ (T Y).left :=
      CostructuredArrow.IsUniversal.lift (universal Y) (CostructuredArrow.mk f)
    have fac {X : C} {Y : D} (f : L.obj X ⟶ Y) : L.map (lift f) ≫ (T Y).hom = f :=
      (universal Y).fac (CostructuredArrow.mk f)
    have lift_comp {X : C} {Y Z : D} (f : L.obj X ⟶ Y) (g : Y ⟶ Z) :
        lift (f ≫ g) = lift f ≫ lift ((T Y).hom ≫ g) := by
      apply (universal Z).hom_ext
      rw [fac, L.map_comp, Category.assoc, fac, ← Category.assoc, fac]
    let R : D ⥤ C :=
      { obj := fun Y => (T Y).left
        map := fun {Y _} f => lift ((T Y).hom ≫ f)
        map_id := by
          intro Y
          apply (universal Y).hom_ext
          simp only [fac, L.map_id, Category.id_comp, Category.comp_id]
        map_comp := by
          intro Y Z W f g
          simpa only [Category.assoc] using lift_comp ((T Y).hom ≫ f) g }
    refine ⟨⟨R, ⟨?_⟩⟩⟩
    exact
      { unit :=
          { app := fun X => lift (𝟙 (L.obj X))
            naturality := by
              intro X X' f
              change f ≫ lift (𝟙 (L.obj X')) =
                lift (𝟙 (L.obj X)) ≫ lift ((T (L.obj X)).hom ≫ L.map f)
              apply (universal (L.obj X')).hom_ext
              rw [L.map_comp, Category.assoc, fac, Category.comp_id,
                ← lift_comp, Category.id_comp, fac] }
        counit :=
          { app := fun Y => (T Y).hom
            naturality := fun _ _ f => fac _ }
        left_triangle_components := fun X => fac (𝟙 (L.obj X))
        right_triangle_components := by
          intro Y
          change lift (𝟙 (L.obj (T Y).left)) ≫
            lift ((T (L.obj (T Y).left)).hom ≫ (T Y).hom) = 𝟙 (T Y).left
          rw [← lift_comp, Category.id_comp]
          apply (universal Y).hom_ext
          rw [fac, L.map_id, Category.id_comp] }
  · intro R S adjR adjS Y
    have e := (counitTerminal adjR Y).uniqueUpToIso (counitTerminal adjS Y)
    exact hC ⟨(CostructuredArrow.proj L Y).mapIso e⟩
