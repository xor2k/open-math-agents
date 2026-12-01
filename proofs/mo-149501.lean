import OMAStatements.S_mo_149501

open OMA.S_mo_149501

private lemma focal_on_line (t : ℝ) : focal (0, 1 / 2, t) := by
  let p : E := (0, t, 1 / 2)
  refine Or.inl ⟨p, by simp [p, cyl], ?_⟩
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst
  have hz := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd
  have hc := (hx.sub ((hx.const_mul 2).mul hz)).prodMk
    (((hx.pow 2).add hz).prodMk hy)
  change HasFDerivAt cyl _ p at hc
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj (1, 0, 0)
  rw [hc.fderiv] at hv
  have hfirst := congrArg Prod.fst hv
  norm_num [p, smul_eq_mul] at hfirst
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_149501.main := by
  intro h
  obtain ⟨ε, hε, hisol⟩ := h 0 (focal_on_line 0)
  have hclose : |ε / 2 - 0| < ε := by
    rw [sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]
    linarith
  have heq := hisol (ε / 2) (focal_on_line (ε / 2)) hclose
  linarith
