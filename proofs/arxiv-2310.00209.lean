import OMAStatements.S_arxiv_2310_00209

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00209.main := by
  intro pPlus pMinus rhoPlus rhoMinus hp hpressure hdensity hforce
  have htraces : pPlus = pMinus := funext hpressure
  rw [← htraces] at hforce
  have hzero : ∀ x, fderiv ℝ pPlus x = 0 := by
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ pPlus x v = 0
    obtain ⟨hplus, hminus, hne⟩ := hdensity x
    have hcross := (div_eq_div_iff hplus.ne' hminus.ne').mp (hforce x v)
    by_contra hn
    exact hne (mul_left_cancel₀ hn hcross).symm
  refine ⟨hzero, pPlus 0, fun x => ?_⟩
  have hx := is_const_of_fderiv_eq_zero hp hzero x 0
  exact ⟨hx, (hpressure x).symm.trans hx⟩
