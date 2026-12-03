import OMAStatements.S_mo_162476

open OMA.S_mo_162476

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_162476.main := by
  constructor
  · change ∀ a b : Fin 3 × Fin 2 × Fin 2, lineSum a = lineSum b → a = b
    first
    | decide
    | intro a b
      rcases a with ⟨d, u, v⟩
      rcases b with ⟨e, x, y⟩
      fin_cases d <;> fin_cases u <;> fin_cases v <;>
        fin_cases e <;> fin_cases x <;> fin_cases y <;> decide
  · decide
