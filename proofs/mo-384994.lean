import OMAStatements.S_mo_384994

open AlgebraicGeometry CategoryTheory

/-- A component dominates a component of the base exactly when its generic point maps to
the generic point of that component. -/
theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S f Z hZ
  constructor
  · rintro ⟨W, hW, hclosure⟩
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    refine ⟨x, W, hx, hW, ?_⟩
    rw [← hclosure]
    exact hx.image f.continuous
  · rintro ⟨x, W, hx, hW, hfx⟩
    exact ⟨W, hW, (hx.image f.continuous).def.symm.trans hfx.def⟩
