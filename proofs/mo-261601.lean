import OMAStatements.S_mo_261601

open OMA.S_mo_261601

theorem OMA.solution : type_of% @OMA.S_mo_261601.main := by
  intro τ hτ
  dsimp only
  intro η
  have hne : star τ - τ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him
    linarith
  let e : Two := ![1, 0, -1, 1, 0, 1]
  have hw : wedge (z₁ τ) (z₁ (star τ)) + wedge (z₂ τ) (z₂ (star τ)) -
      wedge (z₁ τ) (z₂ (star τ)) - wedge (z₂ τ) (z₁ (star τ)) =
      (star τ - τ) • e := by
    ext i
    fin_cases i <;> simp [e, wedge, z₁, z₂, smul_eq_mul] <;> ring
  rw [hw, smul_smul, inv_mul_cancel₀ hne, one_smul]
  simp [pair, diagIntegral, e]
  ring
