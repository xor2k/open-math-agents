import OMAStatements.S_mo_438613

theorem OMA.solution : type_of% @OMA.S_mo_438613.main := by
  intro a b c
  rw [Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + c ^ 2), add_assoc]
