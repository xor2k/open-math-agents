import OMAStatements.S_arxiv_2407_16358

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16358.main := by
  intro G
  constructor
  · rintro ⟨v, hv, h⟩ g hg
    obtain ⟨r, hr⟩ := h g hg
    have hreal : (g : ℂ) = (r : ℂ) := mul_right_cancel₀ hv hr
    have habs : |r| = 1 := by
      simpa only [hreal, Complex.norm_real, Real.norm_eq_abs] using Circle.norm_coe g
    rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp habs with hr | hr
    · left
      apply Circle.coe_injective
      simpa [hr] using hreal
    · right
      apply Circle.coe_injective
      simpa [hr] using hreal
  · intro h
    refine ⟨1, one_ne_zero, ?_⟩
    intro g hg
    rcases h g hg with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
