import OMAStatements.S_mo_335510

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_335510.main := by
  intro C D _ _ L
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f hf
    infer_instance
  · intro X Y Z f g hf hg
    rw [L.map_comp]
    infer_instance
  · intro X Y Z f g hfg hf
    rw [L.map_comp] at hfg
    exact IsIso.of_isIso_comp_left (L.map f) (L.map g)
  · intro X Y Z f g hfg hg
    rw [L.map_comp] at hfg
    exact IsIso.of_isIso_comp_right (L.map f) (L.map g)
  · intro W X Y Z f g h hfg hgh
    rw [L.map_comp] at hfg hgh
    have hg : IsIso (L.map g) := by
      let l := inv (L.map f ≫ L.map g) ≫ L.map f
      let r := L.map h ≫ inv (L.map g ≫ L.map h)
      have hl : l ≫ L.map g = 𝟙 (L.obj Y) := by
        unfold l
        rw [Category.assoc, IsIso.inv_hom_id]
      have hr : L.map g ≫ r = 𝟙 (L.obj X) := by
        unfold r
        rw [← Category.assoc, IsIso.hom_inv_id]
      have e : l = r := by
        rw [← Category.comp_id l, ← hr, ← Category.assoc, hl, Category.id_comp]
      exact ⟨⟨r, hr, e ▸ hl⟩⟩
    have hf := IsIso.of_isIso_comp_right (L.map f) (L.map g)
    have hh := IsIso.of_isIso_comp_left (L.map g) (L.map h)
    refine ⟨hf, hg, hh, ?_⟩
    rw [L.map_comp, L.map_comp]
    infer_instance
