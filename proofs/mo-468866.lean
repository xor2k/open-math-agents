import OMAStatements.S_mo_468866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468866.main) := by
  intro h
  let : ChartedSpace (OMA.S_mo_468866.EuclideanModel 0) PEmpty :=
    { atlas := ∅
      chartAt := fun x => x.elim
      mem_chart_source := fun x => x.elim
      chart_mem_atlas := fun x => x.elim }
  obtain ⟨Y, _, _, _, _, _, _, hconn, f, _, _, _⟩ :=
    h 3 (Nat.lt_succ_self 2) 0 0 PEmpty 0
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  exact (f y).elim
