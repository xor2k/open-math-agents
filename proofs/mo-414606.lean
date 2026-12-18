import OMAStatements.S_mo_414606

open OMA.S_mo_414606 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414606.main) := by
  intro h
  have := h [[2], [1], [1]] (by decide) (by decide) 2 (fun _ => 1)
  revert this
  decide +kernel
