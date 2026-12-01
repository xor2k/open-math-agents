import OMAStatements.S_mo_452244

theorem OMA.solution : type_of% @OMA.S_mo_452244.main := by
  intro G _ _ H V _ _ _ ρ r t
  let ρr : Representation ℂ G V := ρ.comp r
  let ρt : Representation ℂ G V := ρ.comp t
  refine ⟨⟨ρr, fun _ => rfl, ?_⟩, ⟨ρr.tprod ρt.dual, ?_⟩⟩
  · intro hr h
    change ρ.character (r h) = ρ.character h
    rw [hr h]
  · intro g
    rw [Representation.char_tensor, Pi.mul_apply, Representation.char_dual]
    change ρ.character (r g) * ρ.character (t g⁻¹) = _
    rw [map_inv]
