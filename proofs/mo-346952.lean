import OMAStatements.S_mo_346952

open OMA.S_mo_346952
open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  let : TopologicalSpace Empty := ⊥
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
    { atlas := ∅
      chartAt := fun x => x.elim
      mem_chart_source := fun x => x.elim
      chart_mem_atlas := fun x => x.elim }
  let : IsManifold (𝓡 0) ∞ Empty := by
    constructor
  let : T2Space Empty := by
    constructor
    intro x
    exact x.elim
  let : SecondCountableTopology Empty := by infer_instance
  obtain ⟨L, Γ, H, hcΓ, hcH, ⟨e⟩⟩ := h 0 Empty
  let _ : Group L.carrier := L.group
  let _ : TopologicalSpace L.carrier := L.topologicalSpace
  exact (e.symm (Quotient.mk (DoubleCosetSetoid Γ H) (1 : L.carrier))).elim
