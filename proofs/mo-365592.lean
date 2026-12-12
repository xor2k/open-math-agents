import OMAStatements.S_mo_365592

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_365592.main := by
  intro C D S _ _ _ actC actD phi phiL adj σ hσD hσS
  constructor
  · intro c₁ c₂ f s
    dsimp only [OMA.S_mo_365592.oplaxMap]
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
    congr 1
    rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← adj.unit_naturality f,
      Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc, hσD (phiL.map f) s]
  · intro c s₁ s₂ g
    dsimp only [OMA.S_mo_365592.oplaxMap]
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
    congr 1
    have h := (actC.map (adj.unit.app c)).naturality g
    dsimp at h
    rw [← Category.assoc, h, Category.assoc, Category.assoc, hσS (phiL.obj c) g]
