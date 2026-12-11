import OMAStatements.S_mo_236172

theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  let a : ℝ := 1 / (C 1 ^ 2 + 2)
  have hd : 0 < C 1 ^ 2 + 2 := by positivity
  have ha : 0 < a := one_div_pos.mpr hd
  have ha_half : a ≤ 1 / 2 := by
    dsimp [a]
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg (C 1)]
  have ha_sq : a ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha_half) (show 0 ≤ 1 / 2 + a by positivity)]
  let b := Real.sqrt (1 - a ^ 2)
  have hb_half : 1 / 2 ≤ b := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hb : 0 < b := by linarith
  have hb_one : b ≤ 1 := by
    simpa [b] using Real.sqrt_le_sqrt (show 1 - a ^ 2 ≤ 1 by nlinarith [sq_nonneg a])
  have hdiag : Real.sqrt (a ^ 2 + b ^ 2) = 1 := by
    dsimp [b]
    rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_one]
  have h := hC a b ha hb
  rw [hdiag] at h
  have hsq : Real.sqrt (2 * (a + b)) ^ 2 ≤ (C 1 * Real.sqrt (a * b)) ^ 2 := by
    have hl := Real.sqrt_nonneg (2 * (a + b))
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hl.trans h) hl)]
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have harea : C 1 ^ 2 * (a * b) ≤ C 1 ^ 2 * a :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha.le hb_one) (sq_nonneg _)
  have hsmall : C 1 ^ 2 * a < 1 := by
    dsimp [a]
    rw [mul_one_div]
    exact (div_lt_iff₀ hd).2 (by linarith)
  linarith
