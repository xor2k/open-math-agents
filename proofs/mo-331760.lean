import OMAStatements.S_mo_331760

open Set

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if 1 / 2 < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨by linarith [hx.1], by ring⟩
  · intro x hx
    dsimp only
    rw [if_pos hx.1]
    refine ⟨by linarith [hx.1], by ring, by nlinarith [hx.1], rfl⟩
  · intro x hx
    dsimp only
    rw [if_neg (not_lt.mpr hx.2.le)]
    refine ⟨by linarith [hx.2], by ring, by nlinarith [hx.2], by linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro x hx y hy hxy
    nlinarith [hx.1, hy.1]
