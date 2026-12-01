import OMAStatements.S_mo_348763

open CategoryTheory Opposite

private abbrev C₂ := SingleObj (Multiplicative (ZMod 2))

/-- The nonidentity arrow in either factor exchanges the two elements. -/
private def parityPresheaf : (C₂ × C₂)ᵒᵖ ⥤ Type where
  obj _ := ZMod 2
  map f := ↾fun z => z + (Multiplicative.toAdd f.unop.1 + Multiplicative.toAdd f.unop.2)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro z
    change z + (0 + 0) = z
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    change z + ((f.unop.1.toAdd + g.unop.1.toAdd) + (f.unop.2.toAdd + g.unop.2.toAdd)) =
      (z + (f.unop.1.toAdd + f.unop.2.toAdd)) + (g.unop.1.toAdd + g.unop.2.toAdd)
    ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_348763.main := by
  refine ⟨C₂, C₂, inferInstance, inferInstance, parityPresheaf, ?_⟩
  intro X Y h
  obtain ⟨e, he, hnat⟩ := h
  let a : C₂ := SingleObj.star _
  let s : a ⟶ a := Multiplicative.ofAdd (1 : ZMod 2)
  -- Naturality with one factor fixed identifies the images in that factor's coordinate.
  have hfst : (e a a (1 : ZMod 2)).1 = (e a a (0 : ZMod 2)).1 := by
    have h := congrArg Prod.fst (hnat (𝟙 a) s (0 : ZMod 2))
    change (e a a (1 : ZMod 2)).1 = X.map (𝟙 (op a)) (e a a (0 : ZMod 2)).1 at h
    simpa only [Functor.map_id_apply] using h
  have hsnd : (e a a (1 : ZMod 2)).2 = (e a a (0 : ZMod 2)).2 := by
    have h := congrArg Prod.snd (hnat s (𝟙 a) (0 : ZMod 2))
    change (e a a (1 : ZMod 2)).2 = Y.map (𝟙 (op a)) (e a a (0 : ZMod 2)).2 at h
    simpa only [Functor.map_id_apply] using h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (he a a (Prod.ext hfst hsnd))
