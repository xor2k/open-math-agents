import OMAStatements.S_mo_352931

open OMA.S_mo_352931

theorem OMA.solution : type_of% @OMA.S_mo_352931.main := by
  classical
  intro V _ hcard
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · apply SimpleGraph.Connected.mk
    intro u v
    by_cases h : u = v
    · subst v
      exact ⟨SimpleGraph.Walk.nil⟩
    · have hadj : (⊤ : SimpleGraph V).Adj u v := h
      exact hadj.reachable
  · intro u v huv
    have hne : u ≠ v := huv
    have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      simpa [Finset.card_pair hne] using hcard
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hw' : w ≠ u ∧ w ≠ v := by simpa using hw
    exact ⟨w, Ne.symm hw'.1, Ne.symm hw'.2⟩
