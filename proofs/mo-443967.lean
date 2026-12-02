import OMAStatements.S_mo_443967

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  rw [← MonoidHom.mem_ker]
  revert g hg
  change commutator G ≤ χ.ker
  exact Abelianization.commutator_subset_ker χ
