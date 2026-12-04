import OMAStatements.S_mo_102700
open OMA.S_mo_102700

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102700.main) := by
  intro h
  let i : PEmpty → PUnit := fun p => p.elim
  have hinj : Function.Injective i := by
    intro p
    exact p.elim
  let m : MetricSpace PEmpty := MetricSpace.induced i hinj inferInstance
  let _ : TopologicalSpace PEmpty := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : CompactSpace PEmpty := ⟨by
    convert isCompact_empty using 1
    exact Set.eq_empty_of_isEmpty _⟩
  have hr := h PEmpty (by
    intro p
    exact p.elim) PUnit i (by
    exact ⟨⟨Subsingleton.elim _ _⟩, hinj⟩)
  obtain ⟨U, _, _, r, _, _⟩ := hr
  exact (r PUnit.unit).elim
