import OMAStatements.S_mo_294682
import Mathlib

open Bundle Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  have hsq : Continuous (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
    have : Continuous (fun z : TotalSpace F E => (inner ℝ z.2 z.2 : ℝ)) :=
      Continuous.inner_bundle (b := TotalSpace.proj) (v := fun z => z.2) (w := fun z => z.2)
        continuous_id continuous_id
    simpa [real_inner_self_eq_norm_sq] using this
  have hn : Continuous (fun z : TotalSpace F E => ‖z.2‖) := by
    have := (hsq.sqrt)
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  -- local compact pieces
  have loc : ∀ x : B, ∃ K ∈ 𝓝 x, ∀ R : ℝ, IsCompact ({z : TotalSpace F E | ‖z.2‖ ≤ R} ∩ TotalSpace.proj ⁻¹' K) := by
    intro x
    obtain ⟨C, Cpos, hC⟩ := eventually_norm_trivializationAt_lt F E x
    set e := trivializationAt F E x
    have hU : {y | ‖e.continuousLinearMapAt ℝ y‖ < C} ∩ e.baseSet ∈ 𝓝 x :=
      inter_mem hC (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x))
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds hU
    refine ⟨K, hK, fun R => ?_⟩
    have hcomp : IsCompact (e.toPartialHomeomorph.symm '' (K ×ˢ Metric.closedBall (0 : F) (C * |R|))) := by
      apply (hKc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      apply e.toPartialHomeomorph.continuousOn_symm.mono
      rw [e.target_eq]
      exact prod_mono (hKU.trans inter_subset_right) (subset_univ _)
    apply hcomp.of_isClosed_subset
    · exact (isClosed_le hn continuous_const).inter (hKc.isClosed.preimage (FiberBundle.continuous_proj F E))
    · rintro z ⟨hz1, hz2⟩
      have hzb : z.proj ∈ e.baseSet := (hKU hz2).2
      have hzs : z ∈ e.source := by rw [e.source_eq]; exact hzb
      refine ⟨e z, ⟨?_, ?_⟩, e.toPartialHomeomorph.left_inv hzs⟩
      · rw [e.coe_fst hzs]; exact hz2
      · have h1 : (e z).2 = e.continuousLinearMapAt ℝ z.proj z.2 := by
          rw [Trivialization.continuousLinearMapAt_apply (R := ℝ), Trivialization.linearMapAt_def_of_mem _ hzb]; rfl
        rw [Metric.mem_closedBall, dist_zero_right, h1]
        calc ‖e.continuousLinearMapAt ℝ z.proj z.2‖ ≤ ‖e.continuousLinearMapAt ℝ z.proj‖ * ‖z.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * |R| := by
              apply mul_le_mul (hKU hz2).1.le (hz1.trans (le_abs_self R)) (norm_nonneg _) Cpos.le
  choose K hK hKc using loc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun x _ => hK x)
  have hball : ∀ R : ℝ, IsCompact {z : TotalSpace F E | ‖z.2‖ ≤ R} := by
    intro R
    have : {z : TotalSpace F E | ‖z.2‖ ≤ R} = ⋃ x ∈ t, ({z : TotalSpace F E | ‖z.2‖ ≤ R} ∩ TotalSpace.proj ⁻¹' K x) := by
      ext z
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, exists_prop, mem_setOf_eq]
      constructor
      · intro h
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht (mem_univ z.proj))
        exact ⟨x, hx, h, hzx⟩
      · rintro ⟨x, -, h, -⟩; exact h
    rw [this]
    exact t.isCompact_biUnion (fun x _ => hKc x R)
  have hcont : Continuous (fun z : S => ‖z.1.2‖ ^ 2) := hsq.comp continuous_subtype_val
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun L hL => ?_⟩
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  have hemb := hS.isClosedEmbedding_subtypeVal
  have : (fun z : S => ‖z.1.2‖ ^ 2) ⁻¹' L = Subtype.val ⁻¹' ((fun z : TotalSpace F E => ‖z.2‖ ^ 2) ⁻¹' L) := rfl
  rw [this]
  apply hemb.isCompact_preimage
  apply (hball (Real.sqrt R)).of_isClosed_subset (hL.isClosed.preimage hsq)
  intro z hz
  have := hR hz
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, mem_preimage] at this
  simp only [mem_setOf_eq]
  apply Real.le_sqrt_of_sq_le
  exact (le_abs_self _).trans this
