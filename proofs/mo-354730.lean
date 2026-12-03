import OMAStatements.S_mo_354730

open OMA.S_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro s t
    rw [neg_add, Real.exp_add]
  · intro t
    simpa using ((hasDerivAt_id t).neg.exp)
  · intro t ht
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
