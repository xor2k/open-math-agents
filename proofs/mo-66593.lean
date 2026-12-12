import OMAStatements.S_mo_66593

theorem OMA.solution : type_of% @OMA.S_mo_66593.main := by
  intro α _ I hle hmono hidem
  have lift_le {x y : α} (hx : I x = x) (h : x ≤ y) : x ≤ I y :=
    hx.ge.trans (hmono h)
  refine ⟨Set.ext ?_, ?_, ?_⟩
  · intro x
    change I x = x ↔ x ∈ Set.range I
    constructor
    · exact fun hx => ⟨x, hx⟩
    · rintro ⟨y, rfl⟩
      exact hidem y
  · intro S hS
    exact le_antisymm (hle _) (sSup_le fun x hx => lift_le (hS hx) (le_sSup hx))
  · intro hmeet x y hx hy
    constructor
    · exact le_antisymm (hle _) (sup_le (lift_le hx le_sup_left) (lift_le hy le_sup_right))
    · rw [hmeet, hx, hy]
