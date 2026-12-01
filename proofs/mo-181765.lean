import OMAStatements.S_mo_181765

theorem OMA.solution : type_of% @OMA.S_mo_181765.main := by
  intro E _ _ L w a ha v
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [inv_smul_smul₀ ha]
    have hpos := h x hx
    rw [smul_add] at hpos
    exact add_left_cancel hpos
  · intro h x hx
    have hdisp := h (a • x) ⟨x, hx, rfl⟩
    rw [inv_smul_smul₀ ha] at hdisp
    rw [smul_add, hdisp]
