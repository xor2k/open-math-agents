import OMAStatements.S_mo_360350

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  refine ⟨{ toFun := fun a _ => a
            map_add' := fun a b => rfl
            map_smul' := fun r a => rfl },
          { toFun := fun v => v 0
            map_add' := fun u v => rfl
            map_smul' := fun r v => rfl }, ?_⟩
  ext
  rfl
