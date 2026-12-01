import OMAStatements.S_mo_408912

open OMA.S_mo_408912

theorem OMA.solution : type_of% @OMA.S_mo_408912.main := by
  classical
  intro A _ _
  let m : MeasurableSpace A :=
    { MeasurableSet' := fun s => ∃ c : SumCode A, c.eval = s
      measurableSet_empty := ⟨.openSet ∅ isOpen_empty, rfl⟩
      measurableSet_compl := by
        rintro s ⟨c, rfl⟩
        exact ⟨.complement c, rfl⟩
      measurableSet_iUnion := by
        intro f hf
        choose c hc using hf
        refine ⟨.union c, ?_⟩
        change (⋃ i, (c i).eval) = ⋃ i, f i
        simp only [hc] }
  refine ⟨m, fun _ => Iff.rfl, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    exact ⟨.openSet s hs, rfl⟩
  · rintro s t ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨.add c d, rfl⟩
  · intro n hn s hs
    change (∃ c : SumCode A, c.eval = s) at hs
    obtain ⟨c, rfl⟩ := hs
    induction c with
    | openSet s hs => exact hn.1 s hs
    | complement c ih => exact n.measurableSet_compl _ ih
    | union c ih => exact n.measurableSet_iUnion _ ih
    | add c d hc hd => exact hn.2 _ _ hc hd
