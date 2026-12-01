import OMAStatements.S_mo_337578

open OMA.S_mo_337578 in
theorem OMA.solution : type_of% @OMA.S_mo_337578.main := by
  intro hSurj
  -- On component n, the witness has a single nonzero coefficient in degree n.
  obtain ⟨s, hs⟩ := hSurj (fun n => Finsupp.single n (1 : ℚ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s.support
  have hmem : n ∈ (componentComparison s n).support := by
    rw [congrFun hs n, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  exact hn (Finsupp.support_mapRange hmem)
