import OMAStatements.S_mo_273014

open OMA.S_mo_273014

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨Set.Ioo (3 / 5 : ℝ) (4 / 5 : ℝ), rfl, ?_, ?_⟩
  · rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    norm_num
  · intro u hu
    obtain ⟨hu₁, hu₂⟩ := hu
    have harg : 0 < 1 - u ^ 2 := by
      have ha : 0 < 1 - u := by linarith
      have hb : 0 < 1 + u := by linarith
      nlinarith [mul_pos ha hb]
    let s := Real.sqrt (1 - u ^ 2)
    have hs : 0 < s := Real.sqrt_pos.2 harg
    have hsq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt harg.le
    have hform (t : ℝ) : radialSq u t = (1 / 8 : ℝ) ^ 2 + t * (t - s / 4) := by
      change (1 / 8 - s * t) ^ 2 + (u * t) ^ 2 = (1 / 8 : ℝ) ^ 2 + t * (t - s / 4)
      linear_combination t ^ 2 * hsq
    have hhalf : (1 / 2 : ℝ) < u := by linarith
    have hplus : 0 < u + (1 / 2 : ℝ) := by linarith
    have hu_sq : (1 / 2 : ℝ) ^ 2 < u ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hhalf) hplus]
    refine ⟨s / 4, by positivity, ?_, ?_⟩
    · rw [hform]
      ring
    · intro t ht
      obtain ⟨ht₀, htT⟩ := ht
      constructor
      · nlinarith only [hform t, sq_nonneg (t - s / 8), hu_sq, hsq]
      · nlinarith only [hform t, mul_neg_of_pos_of_neg ht₀ (sub_neg.mpr htT)]
