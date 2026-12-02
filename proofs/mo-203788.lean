import OMAStatements.S_mo_203788

open OMA.S_mo_203788 Set Metric
open scoped ContDiff Gradient

theorem OMA.solution : type_of% @OMA.S_mo_203788.main := by
  intro n hn Ω U φ d h
  refine ⟨1, Nat.one_pos, ?_⟩
  by_cases hΩ : Ω.Nonempty
  · let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hboundary : (frontier Ω).Nonempty :=
      nonempty_frontier_iff.mpr ⟨hΩ, fun heq =>
        NormedSpace.unbounded_univ ℝ (Space n) (heq ▸ h.domain_bounded)⟩
    have hbounded : Bornology.IsBounded (frontier Ω) :=
      h.domain_bounded.closure.subset frontier_subset_closure
    have hcompact : IsCompact (frontier Ω) :=
      isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier, hbounded⟩
    obtain ⟨r, hr, hcollar⟩ :=
      hcompact.exists_cthickening_subset_open h.collar_open h.collar_contains
    have hcompactCollar : IsCompact (cthickening r (frontier Ω)) :=
      isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hbounded.cthickening⟩
    have hlocal : LocallyLipschitzOn (cthickening r (frontier Ω)) (residual φ d) := by
      intro x hx
      have hdiff : ContDiffAt ℝ 1 (residual φ d) x :=
        (h.smooth_residual.of_le (by norm_num)).contDiffAt (h.collar_open.mem_nhds (hcollar hx))
      obtain ⟨K, s, hs, hKs⟩ := hdiff.exists_lipschitzOnWith
      exact ⟨K, s, nhdsWithin_le_nhds hs, hKs⟩
    obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompactCollar
    refine ⟨(K : ℝ) + 1, by positivity, r, hr, ?_⟩
    intro x _ hx
    have hx' : x ∈ cthickening r (frontier Ω) :=
      thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt hboundary).mpr hx)
    obtain ⟨y, hy, hdist⟩ := hcompact.exists_infDist_eq_dist hboundary x
    have hxy := hK.dist_le_mul x hx' y (self_subset_cthickening _ hy)
    rw [(h.boundary_values y hy).2, dist_zero_right, ← hdist] at hxy
    calc
      |inner ℝ (residual φ d x) (gradient d x)| ≤ ‖residual φ d x‖ := by
        simpa only [h.unit_normal x (hcollar hx'), mul_one] using
          abs_real_inner_le_norm (residual φ d x) (gradient d x)
      _ ≤ (K : ℝ) * infDist x (frontier Ω) := hxy
      _ ≤ ((K : ℝ) + 1) * (infDist x (frontier Ω)) ^ (1 : ℕ) := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) infDist_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hΩ]
    exact ⟨1, Real.zero_lt_one, 1, Real.zero_lt_one, fun _ hx => (notMem_empty _ hx).elim⟩
