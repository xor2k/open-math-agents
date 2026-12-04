import OMAStatements.S_mo_337249

open OMA.S_mo_337249

theorem OMA.solution : type_of% @OMA.S_mo_337249.main := by
  intro V _ _ _ B hB ℓ
  let e := hB.continuousLinearEquivOfBilin
  let f := InnerProductSpace.toDual ℝ V
  refine ⟨e.symm (f.symm ℓ), ?_⟩
  intro v
  have he : e (e.symm (f.symm ℓ)) = f.symm ℓ := e.apply_symm_apply _
  have hf : f (f.symm ℓ) = ℓ := f.apply_symm_apply _
  calc
    B (e.symm (f.symm ℓ)) v = f (e (e.symm (f.symm ℓ))) v := by
      dsimp [e, f]
      exact (hB.continuousLinearEquivOfBilin_apply _ _).symm
    _ = ℓ v := by rw [he, hf]
