import OMAStatements.S_mo_52952

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

/-- The open thickenings of the boundary decrease to the boundary, and one has finite volume. -/
theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  have hfrontier : Bornology.IsBounded (frontier Ω) :=
    hΩ.closure.subset frontier_subset_closure
  -- Adapted from `exists_open_periodic_superset` in arxiv-2607.03584.lean.
  have hlim : Tendsto (fun r => volume (thickening r (frontier Ω)))
      (𝓝[>] 0) (𝓝 (volume (frontier Ω))) :=
    tendsto_measure_thickening_of_isClosed
      ⟨1, zero_lt_one, (hfrontier.thickening.measure_lt_top (μ := volume)).ne⟩ isClosed_frontier
  exact ⟨fun h => h ▸ hlim, fun h => tendsto_nhds_unique hlim h⟩
