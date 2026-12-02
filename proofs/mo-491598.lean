import OMAStatements.S_mo_491598

theorem OMA.solution : type_of% @OMA.S_mo_491598.main := by
  intro E _ _ s hs hconv
  exact closure_convexHull_extremePoints hs hconv
