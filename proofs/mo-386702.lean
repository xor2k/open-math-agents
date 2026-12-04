import OMAStatements.S_mo_386702

open OMA.S_mo_386702
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C _ _ O A dom cod m hd hc
  dsimp only
  have preserve (W : C) (f g h : W ⟶ A)
      (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom) :
      tripleL dom cod f g h hfg hgh ≫ (pullbackAssoc cod dom cod dom).hom =
        tripleR dom cod f g h hfg hgh := by
    apply pullback.hom_ext
    · simp [tripleL, tripleR, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, L, R, P]
    · apply pullback.hom_ext
      · simp [tripleL, tripleR, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, L, R, P]
      · simp [tripleL, tripleR, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, L, R, P]
  refine ⟨preserve, ?_, ?_⟩
  · constructor
    · intro he
      rw [he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro he
      rw [← he, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · constructor
    · intro he W f g h hfg hgh
      rw [he, ← Category.assoc, preserve]
    · intro he
      let f : L dom cod ⟶ A := l12 dom cod ≫ pullback.fst cod dom
      let g : L dom cod ⟶ A := l12 dom cod ≫ pullback.snd cod dom
      let h : L dom cod ⟶ A := l3 dom cod
      have hfg : f ≫ cod = g ≫ dom := by
        dsimp only [f, g]
        simp only [Category.assoc, pullback.condition]
      have hgh : g ≫ cod = h ≫ dom := by
        dsimp only [g, h]
        rw [Category.assoc]
        exact pullback.condition
      have hl : tripleL dom cod f g h hfg hgh = 𝟙 (L dom cod) := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp [tripleL, f, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, L, P, l12, l3]
          · simp [tripleL, g, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, L, P, l12, l3]
        · simp [tripleL, h, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, L, P, l12, l3]
      have hr := preserve (L dom cod) f g h hfg hgh
      rw [hl, Category.id_comp] at hr
      have hh := he (L dom cod) f g h hfg hgh
      rwa [hl, Category.id_comp, ← hr] at hh
