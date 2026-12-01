import OMAStatements.S_mo_162919

open OMA.S_mo_162919

/-- The orientation-reversing shift makes the volume coefficient change sign
between the endpoints of the vertical unit segment. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162919.main) := by
  intro h
  obtain ⟨_, v, _, hv, _, _, _, hshift, hnonzero⟩ := h (-1) (Or.inr rfl)
  let path (t : ℝ) : E := ![0, 0, t]
  have hpath : Continuous path := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [path] <;> fun_prop
  have hendpoint : shift (-1) (path 0) = path 1 := by
    simp [shift, path]
  have hsign : v (path 1) = -v (path 0) := by
    have heq := hshift (path 0)
    rw [hendpoint] at heq
    simpa using congrArg Neg.neg heq
  have hzero : (0 : ℝ) ∈ Set.uIcc (v (path 0)) (v (path 1)) := by
    rw [hsign]
    rcases le_total (v (path 0)) 0 with hle | hge
    · exact Set.mem_uIcc_of_le hle (neg_nonneg.mpr hle)
    · exact Set.mem_uIcc_of_ge (neg_nonpos.mpr hge) hge
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc (hv.comp hpath).continuousOn hzero
  exact hnonzero (path t) ht
