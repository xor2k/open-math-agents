import OMAStatements.S_mo_498316

theorem OMA.solution : type_of% @OMA.S_mo_498316.main := by
  intro α ι C hC hfin
  have hs : IsCompact {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} := by
    simpa [Set.pi] using isCompact_univ_pi fun (_ : α × α) => isCompact_Icc (a := (-1 : ℝ)) (b := 1)
  have hne : ({K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} ∩ ⋂ i, C i).Nonempty := by
    apply hs.inter_iInter_nonempty C hC
    intro u
    exact hfin u
  rcases hne with ⟨K, hK1, hK2⟩
  exact ⟨K, hK1, Set.mem_iInter.mp hK2⟩
