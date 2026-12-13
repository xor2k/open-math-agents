import OMAStatements.S_mo_328192

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_328192.main := by
  intro X _ _
  exact ⟨inferInstance, NoetherianSpace.isCompact,
    fun U V _ _ _ _ => NoetherianSpace.isCompact (U ∩ V)⟩
