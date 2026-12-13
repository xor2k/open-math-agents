import OMAStatements.S_mo_359608

open ExteriorAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_359608.main := by
  intro k V _ _ _
  refine ⟨fun v => ι_sq_zero v, ?_, ?_⟩
  · intro v w
    exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w)
  · intro n v σ
    have h := (ιMulti k n).map_perm v σ
    rw [ιMulti_apply, ιMulti_apply] at h
    exact h
