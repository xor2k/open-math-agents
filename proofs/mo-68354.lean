import OMAStatements.S_mo_68354
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro c₁₁ c₁₂ c₂₂
  constructor
  · rintro ⟨a, b, ha, hb, h1, h2, h3⟩
    subst h1 h2 h3
    refine ⟨by positivity, by positivity, by positivity, by ring⟩
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases h : c₁₁ = 0
    · subst h
      have : c₁₂ = 0 := by nlinarith
      subst this
      exact ⟨0, Real.sqrt c₂₂, le_refl _, Real.sqrt_nonneg _, by simp, by simp, Real.sq_sqrt h3⟩
    · have hp : 0 < c₁₁ := lt_of_le_of_ne h1 (Ne.symm h)
      have hs : 0 < Real.sqrt c₁₁ := Real.sqrt_pos.2 hp
      have hsq := Real.sq_sqrt h1
      refine ⟨Real.sqrt c₁₁, c₁₂ / Real.sqrt c₁₁, hs.le, by positivity, hsq, by field_simp, ?_⟩
      rw [div_pow, hsq]; field_simp; linarith
