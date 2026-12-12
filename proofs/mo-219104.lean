import OMAStatements.S_mo_219104

open OMA.S_mo_219104

theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    unfold repChar
    rw [map_mul]
    change LinearMap.trace k V ((ρ (h * g)).toLinearMap * (ρ h⁻¹).toLinearMap) = _
    rw [LinearMap.trace_mul_comm]
    change LinearMap.trace k V (ρ h⁻¹ * ρ (h * g)).toLinearMap = _
    rw [← map_mul, inv_mul_cancel_left]
  · intro g
    exact LinearMap.trace_prodMap' _ _
  · intro g
    exact DFunLike.congr_fun (DFunLike.congr_fun (LinearMap.trace_tensorProduct k V W)
      (ρ g).toLinearMap) (σ g).toLinearMap
