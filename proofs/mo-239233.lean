import OMAStatements.S_mo_239233

open OMA.S_mo_239233

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    constructor
    · nlinarith only [hr]
    · ring
  · intro x
    fin_cases x <;> decide
  · decide
  · intro x
    fin_cases x <;> decide
