import OMAStatements.S_mo_332122

open OMA.S_mo_332122

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have h : (x + 1) - (y + 1) - 1 = x - y - 1 := by ring
    rw [h]
  · intro x y _ hx hy _
    have h : x - y - 1 ≤ 0 := by linarith
    rw [max_eq_right h]
    norm_num
  · norm_num [max_def]
