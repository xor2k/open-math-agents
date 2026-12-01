import OMAStatements.S_mo_392844

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ topPD
  constructor
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    refine ⟨ContinuousLinearMap.toSpanSingleton R x, fun r => ?_⟩
    calc
      q (r • x) = r • q x := q.map_smul r x
      _ = ContinuousLinearMap.toSpanSingleton R (f 1) r := by
        simp only [ContinuousLinearMap.toSpanSingleton_apply, hx]
      _ = f r := by rw [ContinuousLinearMap.toSpanSingleton_apply_map_one]
  · intro h
    have : Subsingleton (H d) := h d (Nat.ne_of_gt hd)
    have heq : topPD.symm (0 : ℤ_[p]) = topPD.symm 1 := Subsingleton.elim _ _
    exact zero_ne_one (topPD.symm.injective heq)
