import OMAStatements.S_mo_258462

open OMA.S_mo_258462


theorem OMA.solution : type_of% @OMA.S_mo_258462.main := by
  constructor
  · intro V _ _ _ ω hω
    ext v
    have ht : Filter.Tendsto (fun j => Function.update v j 0) Filter.atTop (nhds v) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_gt_atTop i] with j hj
      rw [Function.update_of_ne (Nat.ne_of_lt hj)]
    have h1 := (hω.tendsto v).comp ht
    have h2 : (ω ∘ fun j => Function.update v j 0) = fun _ => (0 : ℝ) := by
      funext j
      exact ω.map_coord_zero j (Function.update_self j 0 v)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · intro E _ _ _ _ _ hE μ hμ ⟨r, hr, hfin⟩
    obtain ⟨R, f, hR, hf, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hE
    have hR0 : 0 < R := by linarith
    set c := r / (2 * R) with hc
    have hc0 : 0 < c := by positivity
    have hcR : c * R = r / 2 := by
      rw [hc]
      field_simp
    have hcr : c < r / 2 := by
      have := mul_lt_mul_of_pos_left hR hc0
      linarith
    set ρ := c / 2 with hρ
    have hρ0 : 0 < ρ := by positivity
    have htr : ∀ a : E, μ (Metric.ball a ρ) = μ (Metric.ball 0 ρ) := by
      intro a
      have h := MeasureTheory.measure_preimage_add μ a (Metric.ball a ρ)
      have h2 : (fun x => a + x) ⁻¹' Metric.ball a ρ = Metric.ball 0 ρ := by
        ext x
        simp [Metric.mem_ball, dist_eq_norm]
      rw [h2] at h
      exact h.symm
    have hdis : Pairwise (Function.onFun Disjoint fun n => Metric.ball (c • f n) ρ) := by
      intro m n hmn
      apply Metric.ball_disjoint_ball
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le]
      have := mul_le_mul_of_nonneg_left (hsep hmn) hc0.le
      linarith
    have hsub : (⋃ n, Metric.ball (c • f n) ρ) ⊆ Metric.ball 0 r := by
      refine Set.iUnion_subset fun n => Metric.ball_subset_ball' ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hc0.le]
      have := mul_le_mul_of_nonneg_left (hf n) hc0.le
      linarith
    have h0 : μ (Metric.ball 0 ρ) = 0 := by
      by_contra hne
      have h1 := MeasureTheory.measure_iUnion (μ := μ) hdis (fun n => measurableSet_ball)
      simp only [htr] at h1
      rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at h1
      have h2 := MeasureTheory.measure_mono (μ := μ) hsub
      rw [h1] at h2
      exact absurd (lt_of_le_of_lt h2 hfin) (lt_irrefl _)
    have hcov : (Set.univ : Set E) ⊆ ⋃ n, Metric.ball (TopologicalSpace.denseSeq E n) ρ := by
      intro x _
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x hρ0
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    have : μ Set.univ = 0 :=
      MeasureTheory.measure_mono_null hcov
        (MeasureTheory.measure_iUnion_null fun n => (htr _).trans h0)
    exact MeasureTheory.Measure.measure_univ_eq_zero.1 this
