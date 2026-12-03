import OMAStatements.S_mo_239649

open OMA.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hfg : (f / g) * g = f := div_mul_cancel₀ f hg
  have hf : Complex.normSq (f / g) * Complex.normSq g = Complex.normSq f := by
    rw [← Complex.normSq_mul, hfg]
  have hnum :
      Complex.normSq (f / g - z) * Complex.normSq g =
        Complex.normSq (f - z * g) := by
    rw [← Complex.normSq_mul, sub_mul, hfg]
  have hden :
      ((1 + Complex.normSq (f / g)) * (1 + Complex.normSq z)) *
          Complex.normSq g =
        (Complex.normSq f + Complex.normSq g) * (1 + Complex.normSq z) := by
    rw [← hf]
    ring
  have hg_sq : Complex.normSq g ≠ 0 := by
    intro h
    exact hg (Complex.normSq_eq_zero.mp h)
  have hq : 0 < 1 + Complex.normSq (f / g) := by
    linarith [Complex.normSq_nonneg (f / g)]
  have hz : 0 < 1 + Complex.normSq z := by
    linarith [Complex.normSq_nonneg z]
  have hd : (1 + Complex.normSq (f / g)) * (1 + Complex.normSq z) ≠ 0 :=
    ne_of_gt (mul_pos hq hz)
  rw [← hnum, ← hden]
  apply (div_eq_div_iff hd (mul_ne_zero hd hg_sq)).2
  ring
