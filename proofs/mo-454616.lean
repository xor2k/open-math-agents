import OMAStatements.S_mo_454616

theorem OMA.solution : type_of% @OMA.S_mo_454616.main := by
  intro K V B D C A p lattice mul pow unit exp cexp includeD flat forget compare
    avoid onto inj compat ker square underlying torsion
  have pre : ∀ n j, ∃ x, ∀ y, mul n y = lattice j → y = x := by
    intro n j
    by_cases h : ∃ x, mul n x = lattice j
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun y hy => inj n y x (hy.trans hx.symm)⟩
    · exact ⟨lattice j, fun y hy => False.elim (h ⟨y, hy⟩)⟩
  let e := fun n j => Classical.choose (pre n j)
  obtain ⟨v, hv⟩ := avoid e
  obtain ⟨k, hk⟩ := onto v
  have infiniteOrder : ∀ n, pow n (forget (flat (cexp k))) ≠ unit := by
    intro n hn
    rw [underlying, square, hk, compat] at hn
    obtain ⟨j, hj⟩ := ker _ hn
    exact hv n j (Classical.choose_spec (pre n j) v hj)
  refine ⟨cexp k, infiniteOrder, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := torsion a
  rw [ha] at hn
  exact infiniteOrder n hn
