import OMAStatements.S_mo_36998

open scoped ComplexOrder Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_36998.main := by
  intro d T S
  let L := T - S
  change OMA.S_mo_36998.CompletelyPositive L ↔ (L 1).PosSemidef
  constructor
  · intro h
    have h₁ := h 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) Matrix.PosSemidef.one
    let e (i : Fin d) : Fin 1 × Fin d := (0, i)
    have heq : Matrix.submatrix (fun (i j : Fin 1 × Fin d) =>
        L ((1 : Matrix (Fin 1) (Fin 1) ℂ) i.1 j.1) i.2 j.2) e e = L 1 := by
      apply Matrix.ext
      intro i j
      change L ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) i j = L 1 i j
      rw [Matrix.one_apply_eq]
    exact heq ▸ h₁.submatrix e
  · intro h n M hM
    have hL (z : ℂ) : L z = z • L 1 := by
      simpa using L.map_smul z (1 : ℂ)
    have hAmp : (fun (i j : Fin n × Fin d) => L (M i.1 j.1) i.2 j.2) =
        M ⊗ₖ L 1 := by
      ext i j
      rw [hL]
      rfl
    rw [hAmp]
    exact hM.kronecker h
