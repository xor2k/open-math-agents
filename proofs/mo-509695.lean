import OMAStatements.S_mo_509695

open Filter OMA.S_mo_509695
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_509695.main := by
  refine ⟨⟨fun z => z, differentiable_id⟩, ⟨fun _ => 0, differentiable_const _⟩,
    fun _ => ⟨rfl, rfl⟩, ?_, fun _ => 0, analyticAt_const, EventuallyEq.rfl⟩
  rintro ⟨g, hg, he⟩
  have h : Tendsto (fun t : ℂ => t * g t) (𝓝[≠] 0) (𝓝 (0 * g 0)) :=
    (continuousAt_id.mul hg.continuousAt).continuousWithinAt
  have h' : (fun t : ℂ => t * g t) =ᶠ[𝓝[≠] 0] fun _ => 1 := by
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
    change t⁻¹ = g t at ht
    exact ht ▸ mul_inv_cancel₀ (show t ≠ 0 from ht0)
  have e := tendsto_nhds_unique (h.congr' h') tendsto_const_nhds
  exact zero_ne_one (by simpa only [zero_mul] using e : (0 : ℂ) = 1)
