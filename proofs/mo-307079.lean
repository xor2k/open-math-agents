import OMAStatements.S_mo_307079

open OMA.S_mo_307079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307079.main) := by
  intro h
  let r : AbsoluteRoot := ⟨(0, 2), by decide⟩
  let s : AbsoluteRoot := ⟨(0, 3), by decide⟩
  have hr : restrictRoot r = 2 := by decide
  have hs : restrictRoot s = 2 := by decide
  obtain ⟨g, hg⟩ := h 2 (by decide) ⟨r, hr⟩ r s hr hs
  cases g
  · exact (by decide : star false r ≠ s) hg
  · exact (by decide : star true r ≠ s) hg
