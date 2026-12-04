import OMAStatements.S_arxiv_2103_10117

open OMA.S_arxiv_2103_10117

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_10117.main := by
  intro R inst e₁ e₂ v₁₂ v₂₁ w₁₂ w₂₁ g₁ g₂ g₂inv
    hv₁₂ hv₂₁ hinv₂ h₂inv hg₂ hw₁₂ hw₂₁ hg₁
  have hleft : w₁₂ * g₂ = v₁₂ := by
    rw [hw₁₂, mul_assoc, hinv₂, hv₁₂]
  have hright : g₂ * w₂₁ = v₂₁ := by
    rw [hw₂₁, ← mul_assoc, h₂inv, hv₂₁]
  have hfirst : w₁₂ * g₂ * w₂₁ = e₁ - g₁ := by
    rw [hg₁, sub_sub_cancel]
  have hdiff : v₂₁ * v₁₂ = g₂ - e₂ := by
    rw [hg₂, add_sub_cancel_left]
  refine ⟨hfirst, ?_, ?_, hdiff, ?_, ?_⟩
  · rw [← hleft, hfirst]
  · rw [← hright, ← mul_assoc, hfirst]
  · rw [hright, hdiff]
  · rw [mul_assoc, hleft, hdiff]
