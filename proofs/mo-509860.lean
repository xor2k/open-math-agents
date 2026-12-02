import OMAStatements.S_mo_509860

theorem OMA.solution : type_of% @OMA.S_mo_509860.main := by
  refine ⟨fun _ => 0, ?_⟩
  intro n N _ _ _ _ _ _ f g _ _ _ _
  exact ⟨Prod.snd, Prod.snd, contDiff_snd, contDiff_snd,
    fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun p => Subsingleton.elim (f p) (g p)⟩
