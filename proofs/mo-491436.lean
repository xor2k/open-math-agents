import OMAStatements.S_mo_491436

open CategoryTheory OMA.S_mo_491436

theorem OMA.solution : type_of% @OMA.S_mo_491436.main := by
  intro A _ d hd
  refine ⟨?_, ?_, ?_⟩
  · intro x
    funext n
    cases n with
    | zero => rfl
    | succ m => cases m <;> simp [delta, hd]
  · intro x
    constructor
    · exact fun h n => congrFun h (n+1)
    · intro h
      funext n
      cases n with
      | zero => rfl
      | succ m => exact h m
  · intro x y
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨sub_eq_zero.mp (congrFun hz 0), fun n => ⟨z n, congrFun hz (n+1)⟩⟩
    · rintro ⟨h, hs⟩
      choose z hz using hs
      refine ⟨z, ?_⟩
      funext n
      cases n with
      | zero => exact sub_eq_zero.mpr h
      | succ m => exact hz m
