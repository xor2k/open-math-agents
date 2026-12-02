import OMAStatements.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have hden : 0 < 1 + a := by linarith
  by_cases hfg : 0 ≤ f + g
  · rw [if_pos hfg, eq_div_iff hden.ne']
    constructor
    · intro hw
      have hgw : 0 ≤ g + w := by
        by_contra! hneg
        rw [max_eq_left hneg.le, mul_zero, add_zero] at hw
        linarith
      rw [max_eq_right hgw] at hw
      linarith only [hw]
    · intro hw
      have hprod : (g + w) * (1 + a) = f + g := by
        linarith only [hw]
      have hgw : 0 ≤ g + w :=
        nonneg_of_mul_nonneg_left (hprod.symm ▸ hfg) hden
      rw [max_eq_right hgw]
      linarith only [hw]
  · rw [if_neg hfg]
    constructor
    · intro hw
      have hterm : 0 ≤ a * max 0 (g + w) := mul_nonneg ha (le_max_left _ _)
      have hgw : g + w ≤ 0 := by
        linarith [lt_of_not_ge hfg]
      simpa only [max_eq_left hgw, mul_zero, add_zero] using hw
    · rintro rfl
      have hgf : g + w ≤ 0 := by
        linarith [lt_of_not_ge hfg]
      simp only [max_eq_left hgf, mul_zero, add_zero]
