import OMAStatements.S_oeis_a327910

theorem OMA.solution : type_of% @OMA.S_oeis_a327910.main := by
  first | rfl | trivial | decide | norm_num | omega | ring | linarith | simp | aesop
