import OMAStatements.S_arxiv_2607_28614

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp _hl ht hs x
  have hts : 0 < t + s := by linarith
  have hden : 0 < t + s - (2 * p - 1) * t := by
    have hp1 : p ≤ 1 := hp.2
    nlinarith
  have hts_ne : t + s ≠ 0 := ne_of_gt hts
  have hden_ne : t + s - (2 * p - 1) * t ≠ 0 := ne_of_gt hden
  constructor
  · intro hx
    have h0 := congr_fun hx 0
    have h1 := congr_fun hx 1
    simp only [OMA.S_arxiv_2607_28614.driftMatrix, OMA.S_arxiv_2607_28614.driftOffset,
      Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Pi.add_apply, Pi.zero_apply, dotProduct, Fin.sum_univ_two,
      Fin.isValue] at h0 h1
    field_simp [hts_ne] at h0
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      apply eq_div_of_mul_eq hden_ne
      linear_combination -h0
    rw [hx0] at h1
    field_simp [hts_ne, hden_ne] at h1
    have h1' : (t + s) * (x 1 * (t + s - (2 * p - 1) * t) - (2 * l - 1) * s ^ 2) = 0 := by
      linear_combination -h1
    have hx1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      apply eq_div_of_mul_eq hden_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hts_ne)
    funext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    have h0 : (Matrix.mulVec (OMA.S_arxiv_2607_28614.driftMatrix p t s)
        ![(2 * l - 1) * t * s / (t + s - (2 * p - 1) * t),
          (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)] +
        OMA.S_arxiv_2607_28614.driftOffset l t s) 0 = 0 := by
      simp only [OMA.S_arxiv_2607_28614.driftMatrix, OMA.S_arxiv_2607_28614.driftOffset,
        Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Pi.add_apply, dotProduct, Fin.sum_univ_two, Fin.isValue]
      field_simp [hts_ne, hden_ne]
      ring
    have h1 : (Matrix.mulVec (OMA.S_arxiv_2607_28614.driftMatrix p t s)
        ![(2 * l - 1) * t * s / (t + s - (2 * p - 1) * t),
          (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)] +
        OMA.S_arxiv_2607_28614.driftOffset l t s) 1 = 0 := by
      simp only [OMA.S_arxiv_2607_28614.driftMatrix, OMA.S_arxiv_2607_28614.driftOffset,
        Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Pi.add_apply, dotProduct, Fin.sum_univ_two, Fin.isValue]
      field_simp [hts_ne, hden_ne]
      ring
    funext i
    fin_cases i <;> [exact h0; exact h1]
