import OMAStatements.S_mo_507295

open OMA.S_mo_507295

theorem OMA.solution : type_of% @OMA.S_mo_507295.main := by
  intro U _ hU
  rintro ⟨A, C, _, hA, hC, hdecomp⟩
  obtain ⟨x, hx⟩ := hU
  apply zero_ne_one (α := ℝ)
  simpa only [curl, hA x hx 0 1, hA x hx 1 0, hC x hx 2 3, hC x hx 3 2,
    sub_self, zero_add] using hdecomp x hx
