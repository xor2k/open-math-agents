import OMAStatements.S_mo_328494

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_328494.main := by
  intro X _ _ Y _ _ n i hi U hU hiU r hr hri f g hg hclose
  have hImage := isCompact_range hi
  -- adapted from `Poincare.Topology.exists_finite_closedBall_support_neighborhood` in proofs/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R1.H2.R1.H1.lean
  obtain ⟨ρ, hρ, hCompact, hρU⟩ :
      ∃ ρ > 0, IsCompact (Metric.cthickening ρ (Set.range i)) ∧
        Metric.cthickening ρ (Set.range i) ⊆ U := by
    obtain ⟨ρ, hρ, hρU⟩ := hImage.exists_cthickening_subset_open hU hiU
    exact ⟨ρ, hρ, hImage.cthickening, hρU⟩
  have hStay : ∀ᶠ k in atTop, ∀ x, g k x ∈ Metric.cthickening ρ (Set.range i) := by
    filter_upwards [hclose ρ hρ] with k hk x
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_range_self (f k x)) (hk x).le
  constructor
  · filter_upwards [hStay] with k hk
    have hkU : ∀ x, g k x ∈ U := fun x => hρU (hk x)
    exact ⟨Set.range_subset_iff.mpr hkU, hr.comp_continuous (hg k) hkU⟩
  · intro ε hε
    have hUniform : UniformContinuousOn r (Metric.cthickening ρ (Set.range i)) :=
      hCompact.uniformContinuousOn_of_continuous (hr.mono hρU)
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hUniform ε hε
    filter_upwards [hStay, hclose δ hδ] with k hk hkclose x
    have hx : i (f k x) ∈ Metric.cthickening ρ (Set.range i) :=
      Metric.self_subset_cthickening _ (Set.mem_range_self (f k x))
    simpa only [hri] using hdist (g k x) (hk x) (i (f k x)) hx (hkclose x)
