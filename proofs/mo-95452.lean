import OMAStatements.S_mo_95452

open CategoryTheory

private lemma map_isLocal {C : Type*} [Category* C] (P : ObjectProperty C)
    {G : C ⥤ C} (η : 𝟭 C ⟶ G) {X Y : C} {a : X ⟶ Y} (ha : P.isLocal a)
    (hX : P.isLocal (η.app X)) (hY : P.isLocal (η.app Y)) :
    P.isLocal (G.map a) := by
  refine P.isLocal.of_precomp (η.app X) (G.map a) hX ?_
  rw [η.naturality' a]
  exact P.isLocal.comp_mem a (η.app Y) ha hY

theorem OMA.solution : type_of% @OMA.S_mo_95452.main := by
  intro C _ localF L F i j hL lL lF hF
  choose app fac using fun X => (hL X (F.obj X) (lF X)).surjective (j.app X)
  change ∀ X, i.app X ≫ app X = j.app X at fac
  let t : L ⟶ F :=
    { app := app
      naturality := fun {X Y} a => by
        apply (hL X (F.obj Y) (lF Y)).injective
        change i.app X ≫ (L.map a ≫ app Y) = i.app X ≫ (app X ≫ F.map a)
        rw [← Category.assoc, ← i.naturality a, Category.assoc, fac Y,
          ← Category.assoc, fac X]
        exact j.naturality a }
  refine ⟨⟨t, fac, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    apply NatTrans.ext
    funext X
    exact (hL X (F.obj X) (lF X)).injective ((hs X).trans (fac X).symm)
  · intro X
    exact (i.naturality (j.app X)).symm
  · intro X
    exact (ObjectProperty.isLocal_iff_isIso localF (i.app (F.obj X)) (lF X) (lL _)).mp
      (fun Z hZ => hL (F.obj X) Z hZ)
  · intro X Y a ha
    -- Strom's argument tests the equivalence on objects in the image of F.
    let P : ObjectProperty C := fun Z => ∃ T, F.obj T = Z
    have hPa : P.isLocal a := by
      rintro _ ⟨T, rfl⟩
      exact ha (F.obj T) (lF T)
    have hPj (W : C) : P.isLocal (j.app W) := by
      rintro _ ⟨T, rfl⟩
      exact hF W T
    have hFa : IsIso (F.map a) :=
      (P.isLocal_iff_isIso (F.map a) ⟨X, rfl⟩ ⟨Y, rfl⟩).mp
        (map_isLocal P j hPa (hPj X) (hPj Y))
    exact L.map_isIso (F.map a)
