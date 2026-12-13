import OMAStatements.S_mo_475192

theorem OMA.solution : type_of% @OMA.S_mo_475192.main := by
  intro k A _ _ _ _
  haveI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  exact ⟨inferInstance, isNoetherian_of_tower k inferInstance,
    fun P => (IsArtinianRing.isPrime_iff_isMaximal P).mp⟩
