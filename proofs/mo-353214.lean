import OMAStatements.S_mo_353214

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_353214.main := by
  intro C _ _ W X I _ z o a H h₀ h₁ hw Y e
  have : IsIso (W.Q.map (prod.fst : X ⨯ I ⟶ X)) := W.Q_inverts _ hw
  have hs : W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ z)) =
      W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ o)) := by
    rw [← cancel_mono (W.Q.map (prod.fst : X ⨯ I ⟶ X)),
      ← Functor.map_comp, ← Functor.map_comp, prod.lift_fst, prod.lift_fst]
  have hc : W.Q.map (terminal.from X) ≫ W.Q.map a = 𝟙 _ := by
    have h := congrArg (fun t => t ≫ W.Q.map H) hs
    simp only [← Functor.map_comp, h₀, h₁, Functor.map_id] at h
    rw [← Functor.map_comp, h]
  let τ : W.Q ⋙ 𝟭 _ ⟶ W.Q ⋙ (Functor.const W.Localization).obj (W.Q.obj (⊤_ C)) :=
    { app := fun A => W.Q.map (terminal.from A)
      naturality := by
        intro A B f
        simp only [Functor.comp_map, Functor.id_map, Functor.const_obj_map]
        rw [← Functor.map_comp]
        exact congrArg W.Q.map (Subsingleton.elim _ _) }
  let σ := Localization.Construction.natTransExtension τ
  have hσ (A : C) : σ.app (W.Q.obj A) = W.Q.map (terminal.from A) :=
    congrArg (fun t => NatTrans.app t A)
      (Localization.Construction.natTransExtension_hcomp τ)
  refine ⟨⟨⟨W.Q.map a ≫ e.inv⟩, ?_⟩⟩
  intro f
  have h := σ.naturality (f ≫ e.hom)
  rw [hσ, hσ, show terminal.from (⊤_ C) = 𝟙 _ from Subsingleton.elim _ _,
    Functor.map_id] at h
  have ht : (f ≫ e.hom) ≫ W.Q.map (terminal.from X) = 𝟙 _ := by simpa using h
  change f = W.Q.map a ≫ e.inv
  calc
    f = ((f ≫ e.hom) ≫ W.Q.map (terminal.from X)) ≫ W.Q.map a ≫ e.inv := by
      rw [Category.assoc, ← Category.assoc (W.Q.map (terminal.from X)), hc]
      simp
    _ = W.Q.map a ≫ e.inv := by rw [ht, Category.id_comp]
