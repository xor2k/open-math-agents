import OMAStatements.S_mo_82866

open OMA.S_mo_82866

theorem OMA.solution : type_of% @OMA.S_mo_82866.main := by
  constructor
  · refine ⟨fun b => b (1, 0) • dy - b (0, 1) • dx, ?_⟩
    intro a b
    simp [wedge, pairing, dx, dy, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul] <;> ring
  · intro s hs heq
    have h := hs dy dy
    rw [heq] at h
    norm_num [wedge, pairing, dx, dy] at h
