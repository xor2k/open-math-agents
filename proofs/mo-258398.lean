import OMAStatements.S_mo_258398

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258398.main) := by
  intro h
  have hPrinted : OMA.S_mo_258398.PrintedCondition Prop := by
    intro x U _ _
    exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.mem_univ x, by simp, by simp⟩
  letI : RegularSpace Prop := (h Prop).mpr hPrinted
  obtain ⟨t, ht, hClosed, hSubset⟩ :=
    exists_mem_nhds_isClosed_subset (isOpen_singleton_true.mem_nhds (Set.mem_singleton True))
  have hFalse : False ∉ t := by
    intro hf
    have hEq : False = True := Set.mem_singleton_iff.mp (hSubset hf)
    exact Eq.mp hEq.symm True.intro
  have hLe : nhds True ≤ nhds False := by
    rw [nhds_false]
    exact le_top
  have hTrue : True ∉ t := mem_of_mem_nhds (hLe (hClosed.compl_mem_nhds hFalse))
  exact hTrue (mem_of_mem_nhds ht)
