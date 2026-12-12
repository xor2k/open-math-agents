import OMAStatements.S_mo_297253

open OMA.S_mo_297253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297253.main) := by
  intro h
  have heff : IsEffective (0, 1) := ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  have hne : (0, 1) ≠ ((0, 0) : ℝ × ℝ) := by simp
  have hcup (z : ℂ) : cupDeg2 (0, 1) z = -z := by
    simp [cupDeg2, inter, Complex.ofReal_neg, Complex.ofReal_one]
  have hhl : SatisfiesHardLefschetz (0, 1) := by
    refine ⟨Function.bijective_id, ?_⟩
    constructor
    · intro x y hxy
      simpa only [hcup, neg_inj] using hxy
    · intro z
      exact ⟨-z, by rw [hcup, neg_neg]⟩
  have hpos := (h (0, 1) heff hne hhl).1
  exact (not_lt_of_ge (show (0 : ℝ) ≤ 1 from zero_le_one)) (by simpa [inter] using hpos)
