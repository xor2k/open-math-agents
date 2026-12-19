import OMAStatements.S_mo_510404

open CategoryTheory SSet OMA.S_mo_510404

theorem OMA.solution : type_of% @OMA.S_mo_510404.main := by
  intro A B I P T _ _ _ _ _ h g F W power X Y L D R C kan onB onA change natB natA compat
  have eqn (t : hoFunctor.obj T) (e : Y ⟶ t) :
      onA t (L ≫ e) = R.map (onB t e) := by
    have hb := natB Y t e (𝟙 Y)
    rw [Category.id_comp] at hb
    rw [natA, compat, hb, R.map_comp]
  obtain ⟨f, hf⟩ := (kan (C X)).2 (onA X (𝟙 X))
  obtain ⟨a, ha⟩ := (onB X).surjective f
  have left : L ≫ a = 𝟙 X := by
    apply (onA X).injective
    rw [eqn, ha]
    exact hf
  have right : a ≫ L = 𝟙 Y := by
    apply (onB Y).injective
    apply (kan (C Y)).1
    change R.map (onB Y (a ≫ L)) = R.map (onB Y (𝟙 Y))
    rw [← eqn, ← compat, ← Category.assoc, left, Category.id_comp]
  refine ⟨⟨⟨a, left, right⟩⟩, ?_⟩
  intro M Z _ S
  let U := restrict (M.rep a) Z
  have unit : 𝟭 (Diagrams (M.obj Y) Z) ≅ S ⋙ U := by
    refine Iso.trans (M.unit Y Z).symm ?_
    exact (eqToIso (congrArg (fun b : Y ⟶ Y => restrict (M.rep b) Z) right.symm)) ≪≫
      M.comp a L Z
  have counit : U ⋙ S ≅ 𝟭 (Diagrams (M.obj X) Z) := by
    exact (M.comp L a Z).symm ≪≫
      (eqToIso (congrArg (fun b : X ⟶ X => restrict (M.rep b) Z) left)) ≪≫ M.unit X Z
  let E := CategoryTheory.Equivalence.mk S U unit counit
  have : S.IsEquivalence := E.isEquivalence_functor
  exact ⟨inferInstance, (Functor.FullyFaithful.ofFullyFaithful S).map_bijective⟩
