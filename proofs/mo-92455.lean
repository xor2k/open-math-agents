import OMAStatements.S_mo_92455

open OMA.S_mo_92455

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨{
    toFun := fun p => (⟨fun t => (p t).1, continuous_fst.comp p.continuous⟩,
      ⟨fun t => (p t).2, continuous_snd.comp p.continuous⟩)
    invFun := fun q => ⟨fun t => (q.1 t, q.2 t), q.1.continuous.prodMk q.2.continuous⟩
    left_inv := ?_
    right_inv := ?_ }, ?_⟩
  · intro p
    apply ContinuousMap.ext
    intro t
    rfl
  · intro q
    apply Prod.ext
    · apply ContinuousMap.ext
      intro t
      rfl
    · apply ContinuousMap.ext
      intro t
      rfl
  · intro p t
    rfl
