import OMAStatements.S_mo_432854

open OMA.S_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    funext i
    fin_cases i
    · simpa [plane] using congrFun h (0 : Fin 6)
    · simpa [plane] using congrFun h (1 : Fin 6)
    · simpa [plane] using congrFun h (2 : Fin 6)
  · intro a b h
    funext i
    fin_cases i
    · simpa [line] using congrFun h (3 : Fin 6)
    · simpa [line] using congrFun h (4 : Fin 6)
  · intro a b h
    constructor
    · funext i
      fin_cases i
      · simpa [plane, line] using congrFun h (0 : Fin 6)
      · simpa [plane, line] using congrFun h (1 : Fin 6)
      · simpa [plane, line] using congrFun h (2 : Fin 6)
    · funext i
      fin_cases i
      · simpa [plane, line] using (congrFun h (3 : Fin 6)).symm
      · simpa [plane, line] using (congrFun h (4 : Fin 6)).symm
