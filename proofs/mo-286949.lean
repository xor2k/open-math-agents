import OMAStatements.S_mo_286949

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  constructor
  · intro X _ U ι V
    exact inf_iSup_eq U V
  · intro X Y _ _ f hf
    let φ := Opens.comap ⟨f, hf⟩
    exact ⟨φ, map_bot φ, map_top φ, map_inf φ, fun _ V => map_iSup φ V⟩
