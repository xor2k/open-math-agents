import OMAStatements.S_mo_425381

theorem OMA.solution : type_of% @OMA.S_mo_425381.main := by
  intro f x
  first
  | exact SchwartzMap.tsum_eq_tsum_fourier f x
  | exact SchwartzMap.tsum_eq_tsum_fourierIntegral f x
  | have h := @Real.tsum_eq_tsum_fourier_of_rpow_decay
    trace_state
    exact h
