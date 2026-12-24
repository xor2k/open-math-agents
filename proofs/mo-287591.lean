import OMAStatements.S_mo_287591

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_287591.main := by
  intro k _ C D _ _ _ _ _ _ I L R S T e a b he ha hb hs
  obtain ⟨r, l, hr, hl⟩ := hs
  refine ⟨fun X Y => ((a Y (S.obj (I.obj X))).trans (r (I.obj X) (I.obj Y))).trans
      (e X Y).dualMap,
    fun X Y => ((b (T.obj (I.obj Y)) X).trans (l (I.obj X) (I.obj Y))).trans
      (e X Y).dualMap, ?_, ?_⟩
  · intro X Y X' Y' f g t h
    change r (I.obj X') (I.obj Y')
      (a Y' _ (g ≫ t ≫ R.map (S.map (I.map f)))) (e X' Y' h) =
      r (I.obj X) (I.obj Y) (a Y _ t) (e X Y (f ≫ h ≫ g))
    rw [ha, hr, he, he, I.map_comp, I.map_comp]
  · intro X Y X' Y' f g t h
    change l (I.obj X') (I.obj Y')
      (b _ X' (L.map (T.map (I.map g)) ≫ t ≫ f)) (e X' Y' h) =
      l (I.obj X) (I.obj Y) (b _ X t) (e X Y (f ≫ h ≫ g))
    rw [hb, hl, he, he, I.map_comp, I.map_comp]
