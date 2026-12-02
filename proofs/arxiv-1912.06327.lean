import OMAStatements.S_arxiv_1912_06327

open OMA.S_arxiv_1912_06327
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ _ x _
  constructor
  · intro hx
    apply Set.Subset.antisymm
    · exact fun _ h => h.1
    · intro P hP
      obtain ⟨a, L, hL⟩ := hP.1
      have hPa : P = (fun y => a + L y) := funext hL
      have hPdiff : ContDiff ℝ 1 P := by
        rw [hPa]
        exact contDiff_const.add L.contDiff
      have hpos : {y | 0 < P y} ∈ 𝓝 x :=
        continuousAt_const.eventually_lt hPdiff.continuous.continuousAt (hP.2 ▸ hx)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpos
      let χ : ContDiffBump x :=
        ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
      let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => χ y * P y
      have hFdiff : ContDiff ℝ 1 F := χ.contDiff.mul hPdiff
      have hFc : HasCompactSupport F := χ.hasCompactSupport.mul_right
      have hFeq : F =ᶠ[𝓝 x] P :=
        χ.eventuallyEq_one.mono fun y hy => by simp [F, hy]
      have hPderiv : HasFDerivAt P L x := by
        rw [hPa]
        exact (hasFDerivAt_const_add_iff a).2 L.hasFDerivAt
      have hFderiv : fderiv ℝ F x = L := (hPderiv.congr_of_eventuallyEq hFeq).fderiv
      refine ⟨hP, F, ?_, ?_⟩
      · obtain ⟨A, hA⟩ := hFdiff.continuous.abs.bddAbove_range_of_hasCompactSupport hFc.abs
        have hnorm := (hFdiff.continuous_fderiv one_ne_zero).norm
        obtain ⟨B, hB⟩ := hnorm.bddAbove_range_of_hasCompactSupport (hFc.fderiv (𝕜 := ℝ)).norm
        refine ⟨hFdiff, ⟨A, fun y => hA (Set.mem_range_self y)⟩,
          ⟨B, fun y => hB (Set.mem_range_self y)⟩, fun y => ?_⟩
        by_cases hy : y ∈ Metric.ball x r
        · exact mul_nonneg χ.nonneg (le_of_lt (hball hy : 0 < P y))
        · have hz : χ y = 0 := χ.zero_of_le_dist (not_lt.mp hy)
          simp [F, hz]
      · funext y
        rw [jet1, hFeq.eq_of_nhds, hFderiv, hL y, hL x, map_sub]
        ring
  · intro hx
    ext P
    constructor
    · rintro ⟨hP, F, hF, rfl⟩
      have hval : F x = 0 := by
        simpa [jet1, hx] using hP.2
      have hmin : IsLocalMin F x :=
        Filter.Eventually.of_forall fun y => hval.symm ▸ hF.2.2.2 y
      have hderiv : fderiv ℝ F x = 0 := hmin.fderiv_eq_zero
      exact Set.mem_singleton_iff.mpr (by ext y; simp [jet1, hval, hderiv])
    · intro hP
      rw [Set.mem_singleton_iff.mp hP]
      refine ⟨⟨⟨0, 0, by simp⟩, hx.symm⟩, 0, ?_, ?_⟩
      · exact ⟨contDiff_const, ⟨0, by simp⟩, ⟨0, by simp⟩, by simp⟩
      · ext y
        simp [jet1]
