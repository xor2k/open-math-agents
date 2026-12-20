import OMAStatements.S_mo_109636

theorem OMA.solution : type_of% @OMA.S_mo_109636.main := by
  intro f hf a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_contra! h
    exact (hf h).not_ge (ih (f a) h)
