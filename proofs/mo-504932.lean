import OMAStatements.S_mo_504932

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_504932.main := by
  intro C _ D _ F hF
  let embedding := coyoneda (C := D)
  have faithfulEmbedding : embedding.FullyFaithful := Coyoneda.fullyFaithful
  constructor
  · classical
    choose Y hY using hF
    let e (X : Cᵒᵖ) : embedding.obj (Opposite.op (Y X)) ≅ F.obj X :=
      (hY X).some
    let H : Cᵒᵖ ⥤ Dᵒᵖ :=
      { obj := fun X => Opposite.op (Y X)
        map := fun {X X'} f =>
          faithfulEmbedding.preimage ((e X).hom ≫ F.map f ≫ (e X').inv)
        map_id := by
          intro X
          apply faithfulEmbedding.map_injective
          simp
        map_comp := by
          intro X X' X'' f g
          apply faithfulEmbedding.map_injective
          simp }
    have liftIso : H ⋙ embedding ≅ F := NatIso.ofComponents e (by
      intro X X' f
      change embedding.map (faithfulEmbedding.preimage _) ≫ (e X').hom = _
      rw [faithfulEmbedding.map_preimage]
      simp)
    exact ⟨H.unop, ⟨Functor.isoWhiskerRight H.unopOpIso embedding ≪≫ liftIso⟩⟩
  · rintro G G' ⟨e⟩ ⟨e'⟩
    exact ⟨NatIso.removeOp ((faithfulEmbedding.whiskeringRight Cᵒᵖ).preimageIso
      (X := G'.op) (Y := G.op) (e' ≪≫ e.symm))⟩
