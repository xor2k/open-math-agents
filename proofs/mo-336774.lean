import OMAStatements.S_mo_336774

open Set

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hUopen h0 hUconv hUbdd
  have hnhds : U ∈ nhds (0 : E) := hUopen.mem_nhds h0
  have hAbs : Absorbent ℝ U := absorbent_nhds_zero hnhds
  have hVonN : Bornology.IsVonNBounded ℝ U := (NormedSpace.isVonNBounded_iff ℝ).mpr hUbdd
  refine ⟨continuous_gauge hUconv hnhds, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨gauge_nonneg x, gauge_eq_zero hAbs hVonN⟩
  · intro r x hr
    exact gauge_smul_of_nonneg hr x
  · intro x y
    exact gauge_add_le hUconv hAbs x y
  · exact setOfPred_gauge_lt_one_eq_self_of_isOpen hUconv h0 hUopen
