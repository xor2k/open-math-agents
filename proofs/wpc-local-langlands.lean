import OMAStatements.S_wpc_local_langlands

open OMA.S_wpc_local_langlands

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_local_langlands.main) := by
  intro h
  let model : LocalLanglandsModel :=
    { Representation := Unit
      Parameter := Unit
      componentCharacters := fun _ => Unit
      isIrreducibleSmooth := fun _ => True
      parameterMap := fun _ => ()
      isLParameter := fun _ => False
      lFunctionOfRepresentation := fun _ _ => 0
      lFunctionOfParameter := fun _ _ => 0
      epsilonFactorOfRepresentation := fun _ => 0
      epsilonFactorOfParameter := fun _ => 0 }
  exact (h model).2.1 () True.intro
