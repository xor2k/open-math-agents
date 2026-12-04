import OMAStatements.S_mo_252787
open OMA.S_mo_252787
open CategoryTheory CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_252787.main := by
  intro C _ _ _ _ M N L R adjMN adjLR proj F G
  let a := adjMN.comp ((ihom.adjunction F).comp adjLR)
  let b := a.ofNatIsoLeft (proj F)
  exact ⟨(b.rightAdjointUniq (ihom.adjunction (L.obj F))).app G⟩
