import OMAStatements.S_mo_385098

open OMA.S_mo_385098

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  constructor
  · intro z hz
    have hne : (1 : ℂ) + z ≠ 0 := by
      intro h
      have he : z = -(1 : ℂ) := by
        linear_combination h
      simpa [he, norm_neg, norm_one] using hz
    exact pow_pos (norm_pos_iff.mpr hne) 2
  · intro ε hε
    let d : ℝ := min (ε / 2) (1 / 2)
    have hd : 0 < d := lt_min (by linarith) (by norm_num)
    have hd_half : d ≤ 1 / 2 := min_le_right _ _
    have hd_eps : d ≤ ε / 2 := min_le_left _ _
    refine ⟨((d - 1 : ℝ) : ℂ), ?_, ?_⟩
    · have hneg : d - 1 < 0 := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
      linarith
    · have hs : (1 : ℂ) + ((d - 1 : ℝ) : ℂ) = (d : ℂ) := by
        push_cast <;> ring
      rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      calc
        d ^ 2 ≤ d := by
          have hprod := mul_nonneg hd.le (show 0 ≤ 1 - d by linarith)
          nlinarith only [hprod]
        _ < ε := by linarith
