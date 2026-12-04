import OMAStatements.S_mo_302981

open OMA.S_mo_302981

theorem OMA.solution : type_of% @OMA.S_mo_302981.main := by
  intro 𝕜 _ H K _ _ _ _ _ _ T
  let S : Submodule 𝕜 H := LinearMap.ker T.toLinearMap
  letI : CompleteSpace ↥S := T.completeSpace_ker
  refine ⟨↥S, inferInstance, inferInstance, inferInstance, S.subtypeL, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change T (x : H) = 0
    have hx : (x : H) ∈ LinearMap.ker T.toLinearMap := x.property
    exact LinearMap.mem_ker.mp hx
  · apply ContinuousLinearMap.ext
    intro x
    change (ContinuousLinearMap.adjoint S.subtypeL) (S.subtypeL x) = x
    apply ext_inner_left 𝕜
    intro y
    exact ContinuousLinearMap.adjoint_inner_right S.subtypeL y (S.subtypeL x)
  · intro X _ _ _ f hf
    have hmem (x : X) : f x ∈ S := by
      change f x ∈ LinearMap.ker T.toLinearMap
      apply LinearMap.mem_ker.mpr
      exact congrArg (fun A : X →L[𝕜] K => A x) hf
    refine ⟨f.codRestrict S hmem, ContinuousLinearMap.subtypeL_comp_codRestrict f S hmem, ?_⟩
    intro g hg
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun A : X →L[𝕜] H => A x) hg
