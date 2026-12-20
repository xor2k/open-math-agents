import OMAStatements.S_mo_64363

theorem OMA.solution : type_of% @OMA.S_mo_64363.main := by
  intro K E _ _ D
  constructor
  · intro h e hn
    apply D.not_semistable_imp_bad e
    intro hs
    exact hn ((D.const_iff_EndZ e hs).mp (h e hs))
  · intro h e hs
    apply (D.const_iff_EndZ e hs).mpr
    by_contra hn
    exact D.semistable_not_bad_of_not_EndZ e hs hn (h e hn)
