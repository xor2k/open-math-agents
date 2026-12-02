import OMAStatements.S_mo_294682
import Mathlib

open Bundle FiberBundle Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  classical
  let q : TotalSpace F E → ℝ := fun z ↦ ‖z.2‖ ^ 2
  have hq : Continuous q := by
    simpa only [q, real_inner_self_eq_norm_sq] using
      (Continuous.inner_bundle (F := F) (E := E)
        (b := fun z : TotalSpace F E ↦ z.1) (v := fun z ↦ z.2) (w := fun z ↦ z.2)
        continuous_id continuous_id)
  let p : TotalSpace F E → B × ℝ := fun z ↦ (z.1, q z)
  have hp : IsProperMap p := by
    have hpc : Continuous p := (FiberBundle.continuous_proj F E).prodMk hq
    -- The closed preimage lies in a compact set.
    -- adapted from `isProperMap_vieta_comp_unordered` in mo-402743.lean
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hpc, fun {K} hK ↦ ?_⟩
    obtain ⟨M, hM⟩ := hK.bddAbove_image (f := Prod.snd) continuous_snd.continuousOn
    let R := Real.sqrt (max M 0)
    have hR : ∀ z ∈ p ⁻¹' K, ‖(z : TotalSpace F E).2‖ ≤ R := by
      intro z hz
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (le_max_right M 0)]
      exact (hM ⟨p z, hz, rfl⟩).trans (le_max_left M 0)
    let e := fun x : B ↦ trivializationAt F E x
    have hlocal (x : B) : ∃ (C : ℝ) (U : Set B), 0 < C ∧ U ∈ 𝓝 x ∧ IsCompact U ∧
        ∀ y ∈ U, y ∈ (e x).baseSet ∧ ‖(e x).continuousLinearMapAt ℝ y‖ < C := by
      obtain ⟨C, hC, hb⟩ := eventually_norm_trivializationAt_lt F E x
      have he : (e x).baseSet ∈ 𝓝 x :=
        (e x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt' x)
      obtain ⟨U, hU, hsub, hcompact⟩ := local_compact_nhds (inter_mem he hb)
      exact ⟨C, U, hC, hU, hcompact, fun _ hy ↦ hsub hy⟩
    choose C U hC hU hUc hUb using hlocal
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
    let D (x : B) := (e x).toOpenPartialHomeomorph.symm ''
      (U x ×ˢ Metric.closedBall (0 : F) (C x * R))
    have hDc (x : B) : IsCompact (D x) := by
      apply ((hUc x).prod (isCompact_closedBall _ _)).image_of_continuousOn
      exact (e x).toOpenPartialHomeomorph.continuousOn_symm.mono
        (fun a ha ↦ (e x).mk_mem_target.mpr (hUb x a.1 ha.1).1)
    refine (t.isCompact_biUnion (fun x _ ↦ hDc x)).of_isClosed_subset
      (hK.isClosed.preimage hpc) ?_
    intro z hz
    have hzU : z.1 ∈ ⋃ x ∈ t, U x := by rw [ht]; trivial
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp hzU
    have hbase := (hUb x z.1 hzx).1
    have hsource : z ∈ (e x).source := (e x).mem_source.mpr hbase
    refine mem_iUnion₂.mpr ⟨x, hxt, e x z, ⟨?_, ?_⟩, (e x).symm_apply_apply hsource⟩
    · rw [(e x).coe_fst hsource]
      exact hzx
    · rw [Metric.mem_closedBall, dist_zero_right,
        ← (e x).continuousLinearMapAt_apply_of_mem ℝ hbase z.2]
      exact ((e x).continuousLinearMapAt ℝ z.1).le_opNorm z.2 |>.trans
        (mul_le_mul (hUb x z.1 hzx).2.le (hR z hz) (norm_nonneg _) (hC x).le)
  exact (isProperMap_snd_of_compactSpace.comp hp).restrict hS
