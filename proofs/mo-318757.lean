import OMAStatements.S_mo_318757

open OMA.S_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hnonneg hzero hreal v hv
  by_contra! hsum
  have hqv : q v = 0 := by
    linarith [hnonneg v, hnonneg (J v)]
  have hqJv : q (J v) = 0 := by
    linarith [hnonneg v, hnonneg (J v)]
  exact hv (hreal v ((hzero v).mp hqv) ((hzero (J v)).mp hqJv))
