import OMAStatements.S_oeis_a324248

-- Scan the starting values in order, retaining those with no drop in the first five steps.
theorem OMA.solution : type_of% @OMA.S_oeis_a324248.main := by
  decide +kernel
