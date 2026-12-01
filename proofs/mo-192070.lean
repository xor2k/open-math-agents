import OMAStatements.S_mo_192070

theorem OMA.solution : type_of% @OMA.S_mo_192070.main := by
  intro M _ _ S ε hε cover L segments
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨γ, h0, h1, hdist⟩ := segments i j
    have hend := hdist ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩
    change dist (i : M) (j : M) = L i j
    rw [h0, h1] at hend
    norm_num at hend
    exact hend
  · exact Isometry.of_dist_eq fun _ _ => rfl
  · refine Metric.hausdorffDist_le_of_mem_dist hε.le ?_ ?_
    · intro x _
      exact ⟨x, Set.mem_univ x, by simpa using hε.le⟩
    · intro x _
      obtain ⟨s, hs⟩ := cover x
      exact ⟨(s : M), ⟨s, rfl⟩, hs.le⟩
