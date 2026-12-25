import OMAStatements.S_mo_456559

theorem OMA.solution : type_of% @OMA.S_mo_456559.main := by
  intro G X instG instX H hN R hR
  simp only [OMA.S_mo_456559.fixedBy]
  refine ⟨?_, ?_⟩
  · intro x hx g h hh
    have hmem : g⁻¹ * h * g ∈ H := by
      have h2 := hN.conj_mem h hh g⁻¹
      rw [inv_inv] at h2
      exact h2
    have h1 : (g⁻¹ * h * g) • x = x := hx _ hmem
    have h3 : h * g = g * (g⁻¹ * h * g) := by group
    calc h • g • x = (h * g) • x := (mul_smul h g x).symm
      _ = (g * (g⁻¹ * h * g)) • x := by rw [h3]
      _ = g • ((g⁻¹ * h * g) • x) := mul_smul _ _ _
      _ = g • x := by rw [h1]
  · intro x
    constructor
    · intro hall
      exact ⟨fun h _ => hall h, fun r _ => hall r⟩
    · rintro ⟨hH, hRx⟩ g
      obtain ⟨r, hr, h, hh, rfl⟩ := hR g
      rw [mul_smul, hH h hh, hRx r hr]
