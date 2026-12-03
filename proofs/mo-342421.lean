import OMAStatements.S_mo_342421

open Set

theorem OMA.solution : type_of% @OMA.S_mo_342421.main := by
  intro X _ Ω A hΩ_open hΩ_compact hA_open h_front f
  let K : Set X := closure Ω \ A
  have hK_compact : IsCompact K := hΩ_compact.diff hA_open
  let S : Set Ω := (↑) ⁻¹' K
  have hS_image : ((↑) : Ω → X) '' S = K := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right, S]
    constructor
    · rintro ⟨_, hx⟩
      exact hx
    · intro hx
      have hx_clos : x ∈ closure Ω := hx.1
      have hx_notA : x ∉ A := hx.2
      have hx_not_front : x ∉ frontier Ω := fun h => hx_notA (h_front h)
      have hx_int : x ∈ interior Ω := by
        by_contra h
        exact hx_not_front ⟨hx_clos, h⟩
      exact ⟨interior_subset hx_int, hx⟩
  have hS_compact : IsCompact S := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hS_image]
    exact hK_compact
  have hfS_compact : IsCompact (f '' S) := hS_compact.image f.continuous
  let g : Metric.ball (0 : ℂ) 1 → ℝ := fun w => ‖(w : ℂ)‖
  have hg_cont : Continuous g := continuous_norm.comp continuous_subtype_val
  by_cases hne : (f '' S).Nonempty
  · obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hfS_compact.exists_isMaxOn hne hg_cont.continuousOn
    have hw₀_lt : g w₀ < 1 := by
      simpa [g] using mem_ball_zero_iff.mp w₀.2
    have hw₀_nonneg : 0 ≤ g w₀ := norm_nonneg _
    refine ⟨(1 - g w₀) / 2, by linarith, by linarith, ?_⟩
    intro z hz
    by_contra hzA
    have hzS : z ∈ S := ⟨subset_closure z.2, hzA⟩
    have hfz_le : g (f z) ≤ g w₀ := hw₀_max (mem_image_of_mem f hzS)
    dsimp [g] at hfz_le
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro z _
    by_contra hzA
    have hzS : z ∈ S := ⟨subset_closure z.2, hzA⟩
    exact hne ⟨f z, mem_image_of_mem f hzS⟩
