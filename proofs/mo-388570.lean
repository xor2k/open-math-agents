import OMAStatements.S_mo_388570

theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb hsum
  have hc : c ≤ max c d := le_max_left c d
  have hd : d ≤ max c d := le_max_right c d
  exact max_le (by linarith) (by linarith)
