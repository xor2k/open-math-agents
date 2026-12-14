import OMAStatements.S_mo_59775

theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  constructor
  · intro S
    classical
    refine ⟨fun n => decide (n ∈ S), fun n _ => decide (n ∈ S), ?_, ?_⟩
    · intro n x
      rfl
    · intro n x
      simp
  · intro f e
    refine ⟨e, ?_⟩
    cases h : f e e <;> simp [h]
