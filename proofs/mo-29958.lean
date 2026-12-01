import OMAStatements.S_mo_29958

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_29958.main := by
  intro E F _ _ _ _ _ _ A C S v eigenvalue
  have hrange : Sᗮ = C.adjoint.range := C.orthogonal_ker
  -- The residual lies in the orthogonal complement precisely when its projection vanishes.
  -- adapted from `schurOp_mem_orthogonal` in mo-478333.lean
  have hresidual : S.orthogonalProjectionOnto (A v) = eigenvalue • v ↔
      eigenvalue • (v : E) - A v ∈ C.adjoint.range := by
    rw [← hrange, ← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, map_smul,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, sub_eq_zero, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hresidual, LinearMap.mem_range]
    exact exists_congr fun m => by rw [eq_sub_iff_add_eq, add_comm (C.adjoint m)]
  · intro h
    rw [h]
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self (eigenvalue • v)
  · intro hmem h
    have hfix := S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A v, hmem⟩
    exact congrArg Subtype.val (hfix.symm.trans h)
