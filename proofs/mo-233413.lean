import OMAStatements.S_mo_233413

open OMA.S_mo_233413

theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨mul, hmul⟩
  let p : FreePath := ContinuousMap.const I (0 : I)
  let q : FreePath := ContinuousMap.const I (1 : I)
  have midpoint : leftHalf (1 : I) = rightHalf (0 : I) := by
    apply Subtype.ext
    change (1 : ℝ) / 2 = (0 + 1) / 2
    rw [zero_add]
  have hleft := (hmul p q 1).1
  have hright := (hmul p q 0).2
  rw [midpoint] at hleft
  have h : (0 : I) = 1 := hleft.symm.trans hright
  exact zero_ne_one (congrArg Subtype.val h)
