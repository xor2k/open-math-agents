import OMAStatements.S_mo_347266

theorem OMA.solution : type_of% @OMA.S_mo_347266.main := by
  intro R V M _ _ _ _ _ n X α
  apply AlternatingMap.ext
  intro v
  exact α.map_eq_zero_of_eq (Fin.cons X (Fin.cons X v))
    (i := (0 : Fin (n + 1)).succ) (j := 0) rfl (Fin.succ_ne_zero _)
