import OMAStatements.S_mo_177326

theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  intro L _ D hd
  let f : L → Set D := fun x => {d | d.val < x}
  have sep : ∀ x y : L, x < y → f x ≠ f y := by
    intro x y hxy heq
    obtain ⟨d, hdD, hxd, hdy⟩ := hd x y hxy
    have hm : (⟨d, hdD⟩ : D) ∈ f y := hdy
    rw [← heq] at hm
    exact (not_lt_of_ge hxd.le) hm
  rw [← Cardinal.mk_set]
  apply Cardinal.mk_le_of_injective (f := f)
  intro x y h
  exact le_antisymm (le_of_not_gt (fun hyx => sep y x hyx h.symm))
    (le_of_not_gt (fun hxy => sep x y hxy h))
