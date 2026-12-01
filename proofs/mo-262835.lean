import OMAStatements.S_mo_262835

theorem OMA.solution : type_of% @OMA.S_mo_262835.main := by
  intro R C _ _ _
  refine ⟨fun B _ _ =>
    (MonoidHom.toHomUnitsMulEquiv (G := C) (M := B)).toEquiv.symm.trans
      (MonoidAlgebra.lift R B C), ?_⟩
  intro B D _ _ _ _ f χ
  apply (MonoidAlgebra.lift R D C).symm.injective
  apply MonoidHom.ext
  intro c
  simp [MonoidHom.toHomUnitsMulEquiv]
