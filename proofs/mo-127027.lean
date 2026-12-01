import OMAStatements.S_mo_127027

open OMA.S_mo_127027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127027.main) := by
  intro h
  let X : Surface := {0}
  let W : Surface := {0, 1}
  let idX : Map X X := ⟨Equiv.refl _, fun _ hi => hi⟩
  let t : Map W X := ⟨Equiv.refl _, by decide⟩
  let s : Map W X := ⟨Equiv.swap 0 1, by decide⟩
  have heq := h X X ⟨X, idX, idX, rfl⟩ W t s
  -- The coefficient of the exceptional curve over 0 is 1 for t and 0 for s.
  have h0 := congrArg (fun D : PicCoords => D.2 0) heq
  exact (by decide : (1 : ℤ) ≠ 0) h0
