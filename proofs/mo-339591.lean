import OMAStatements.S_mo_339591

open OMA.S_mo_339591

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha₀
  have hQ (x : ℝ) : Q x x x = 0 := by
    unfold Q
    ring
  refine ⟨fun s => a₀ - 4 * s, fun _ => 2 / a₀, by simp, rfl, ?_⟩
  intro t _ ht
  have hpos : 0 < a₀ - 4 * t := by
    linarith
  have ha : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (-4) t := by
    have h := (hasDerivAt_const t a₀).sub
      ((hasDerivAt_id t).const_mul (4 : ℝ))
    change HasDerivAt (fun s : ℝ => a₀ - 4 * s) (0 - 4 * 1) t at h
    simpa only [mul_one, zero_sub] using h
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · rw [show (-2 : ℝ) * 2 = -4 by norm_num]
    exact ha
  · simpa only [hQ, neg_zero] using (hasDerivAt_const t (2 / a₀))
  · have hquot := (hasDerivAt_const t (2 : ℝ)).div ha (ne_of_gt hpos)
    change HasDerivAt (fun s : ℝ => 2 / (a₀ - 4 * s))
      ((0 * (a₀ - 4 * t) - 2 * (-4)) / (a₀ - 4 * t)^2) t at hquot
    have heq :
        (0 * (a₀ - 4 * t) - 2 * (-4)) / (a₀ - 4 * t)^2 =
          2 * (2 / (a₀ - 4 * t))^2 := by
      field_simp [ne_of_gt hpos] <;> ring
    rw [heq] at hquot
    simpa only [hQ, neg_zero, zero_add] using hquot
  · intro htpos
    change 2 / a₀ < 2 / (a₀ - 4 * t)
    apply (div_lt_div_iff₀ ha₀ hpos).2
    linarith
