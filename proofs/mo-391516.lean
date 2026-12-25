import OMAStatements.S_mo_391516

open OMA.S_mo_391516

theorem OMA.solution : type_of% @OMA.S_mo_391516.main := by
  intro X tp haus compact conn charts man f J d h g holo gen localChart pos rigid cells
  obtain ⟨x, hx⟩ := gen
  have regular (y : X) : J y ≠ 0 := by
    rw [holo.apply_eq_of_compactSpace y x]
    exact hx
  have loc : IsLocalHomeomorph f := fun y => localChart y (regular y)
  have cover : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp loc
  obtain ⟨c,l,hc,hl,lift⟩ := cells cover
  have n (i : Fin 7) : l i = c i * d := by
    obtain ⟨e⟩ := lift i
    simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr e
  have euler : alt l = alt c * (d : ℤ) := by
    simp only [alt, n, Nat.cast_mul]
    ring
  rw [hc, hl] at euler
  have ne : bettiEuler h g ≠ 0 := by unfold bettiEuler; omega
  have hd : (d : ℤ) = 1 := mul_left_cancel₀ ne (euler.symm.trans (mul_one _).symm)
  exact ⟨cover, by omega⟩
