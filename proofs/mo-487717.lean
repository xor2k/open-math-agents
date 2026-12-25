import OMAStatements.S_mo_487717

/-!
Source: https://mathoverflow.net/questions/487717
Credit: @Kay0k1

Proves strict ellipticity iff positive scalar curvature R > 0 for a coupled
horizontal-vertical principal symbol <xi, xi>_H + R * <eta, eta>_V.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487717.main := by
  intro H V _ _ _ _ _ R
  constructor
  · intro hellip
    obtain ⟨η, hη⟩ := exists_ne (0 : V)
    have hne : ((0 : H), η) ≠ ((0 : H), (0 : V)) := by
      intro h
      exact hη (congr_arg Prod.snd h)
    have hpos := hellip 0 η hne
    rw [inner_zero_left, zero_add] at hpos
    have hη_pos : 0 < @inner ℝ V _ η η := real_inner_self_pos.mpr hη
    exact pos_of_mul_pos_left hpos hη_pos.le
  · intro hR ξ η hne
    have hξ_nonneg : 0 ≤ @inner ℝ H _ ξ ξ := real_inner_self_nonneg
    have hη_nonneg : 0 ≤ @inner ℝ V _ η η := real_inner_self_nonneg
    by_cases hξ : ξ = 0
    · have hη : η ≠ 0 := by
        intro hη0
        exact hne (Prod.ext hξ hη0)
      have hη_pos : 0 < @inner ℝ V _ η η := real_inner_self_pos.mpr hη
      linarith [mul_pos hR hη_pos]
    · have hξ_pos : 0 < @inner ℝ H _ ξ ξ := real_inner_self_pos.mpr hξ
      linarith [mul_nonneg hR.le hη_nonneg]
