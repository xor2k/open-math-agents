import OMAStatements.S_mo_451607

open OMA.S_mo_451607

theorem OMA.solution : type_of% @OMA.S_mo_451607.main := by
  let b : ℝ → ℝ := fun y => min 2 (2 * Real.sqrt y)
  refine ⟨b, ?_, ?_, fun _ => 0, fun t => t * t, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.min (continuous_const.mul Real.continuous_sqrt)
  · intro y
    exact ⟨le_min (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg y)),
      min_le_left _ _⟩
  · norm_num
  · norm_num
  · intro t _
    have hb : b 0 = 0 := by norm_num [b]
    simpa only [hb] using (hasDerivAt_const t (0 : ℝ))
  · intro t ht
    have hs : Real.sqrt (t * t) = t := by
      rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1]
    have hb : b (t * t) = 2 * t := by
      dsimp [b]
      rw [hs, min_eq_right]
      linarith [ht.2]
    have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h := hid.mul hid
    change HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t at h
    simpa [hb, two_mul] using h
