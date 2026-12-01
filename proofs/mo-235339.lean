import OMAStatements.S_mo_235339

open Set
open scoped Manifold ContDiff

-- adapted from `chart_inside_n` in PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R1.H2.R1.H1.R1.H2.lean
private theorem coordinateNeighborhood {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (e : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ e.source)
    {s : Set M} (hs : IsOpen s) (hxs : x ∈ s) :
    ∃ U : Set E, IsOpen U ∧ e x ∈ U ∧ e ⁻¹' U ∩ e.source ⊆ s := by
  refine ⟨e '' (e.source ∩ s), e.isOpen_image_source_inter hs, ⟨x, ⟨hx, hxs⟩, rfl⟩, ?_⟩
  rintro z ⟨⟨w, ⟨hw, hws⟩, hwz⟩, hz⟩
  exact e.injOn hw hz hwz ▸ hws

theorem OMA.solution : type_of% @OMA.S_mo_235339.main := by
  intro M n c smooth
  let E := EuclideanSpace ℝ (Fin n)
  let : TopologicalSpace M := c.toTopologicalSpace
  let : ChartedSpace E M := c.toChartedSpace
  constructor
  · apply isManifold_of_contDiffOn
    intro e f he hf
    change e ∈ ⋃ (p : PartialEquiv M E) (hp : p ∈ c.atlas),
      {c.openPartialHomeomorph p hp} at he
    change f ∈ ⋃ (p : PartialEquiv M E) (hp : p ∈ c.atlas),
      {c.openPartialHomeomorph p hp} at hf
    simp only [mem_iUnion, mem_singleton_iff] at he hf
    obtain ⟨e, he, rfl⟩ := he
    obtain ⟨f, hf, rfl⟩ := hf
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id_eq, range_id, inter_univ, id_eq]
    exact smooth e f he hf
  · let chart (x : M) : OpenPartialHomeomorph M E :=
      c.openPartialHomeomorph (c.chartAt x) (c.chart_mem_atlas x)
    rw [t2Space_iff]
    constructor
    · intro h x y hxy
      obtain ⟨s, t, hs, ht, hx, hy, hst⟩ := h hxy
      obtain ⟨U, hU, hxU, hUs⟩ := coordinateNeighborhood (chart x) (c.mem_chart_source x) hs hx
      obtain ⟨V, hV, hyV, hVt⟩ := coordinateNeighborhood (chart y) (c.mem_chart_source y) ht hy
      exact ⟨U, V, hU, hV, hxU, hyV, hst.mono hUs hVt⟩
    · intro h x y hxy
      obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := h x y hxy
      refine ⟨(chart x) ⁻¹' U ∩ (chart x).source, (chart y) ⁻¹' V ∩ (chart y).source,
        ?_, ?_, ⟨hx, c.mem_chart_source x⟩, ⟨hy, c.mem_chart_source y⟩, hUV⟩
      · simpa only [inter_comm] using (chart x).isOpen_inter_preimage hU
      · simpa only [inter_comm] using (chart y).isOpen_inter_preimage hV
