import OMAStatements.S_mo_82866

open OMA.S_mo_82866

theorem OMA.solution : type_of% @OMA.S_mo_82866.main := by
  constructor
  · refine ⟨fun b => -(b (0, 1)) • dx + b (1, 0) • dy, ?_⟩
    intro a b
    simp [wedge, pairing, dx, dy, LinearMap.fst_apply, LinearMap.snd_apply]
    <;> ring
  · intro s hs h
    have he := hs dy dy
    rw [h] at he
    norm_num [wedge, pairing, dx, dy, LinearMap.fst_apply, LinearMap.snd_apply] at he
