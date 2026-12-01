import OMAStatements.S_mo_263039

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_263039.main := by
  intro R M _ _ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro h n r T hT
    have hrel : (∑ i, r i • T i) = 0 := by
      apply LinearMap.ext
      intro x
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using hT x
    obtain ⟨k, a, U, hU, ha⟩ := h hrel
    refine ⟨k, a, U, ha, fun i x => ?_⟩
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using DFunLike.congr_fun (hU i) x
  · intro h n r T hrel
    have hT (x : M) : ∑ i, r i • T i x = 0 := by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using
        DFunLike.congr_fun hrel x
    obtain ⟨k, a, U, ha, hU⟩ := h n r T hT
    refine ⟨k, a, U, fun i => ?_, ha⟩
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using hU i x
