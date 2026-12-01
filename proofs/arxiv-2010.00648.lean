import OMAStatements.S_arxiv_2010_00648

private theorem affine_exp_bound (a b c y : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : 0 ≤ 1 - a + Real.log (c * b)) : y ≤ c * Real.exp (-(a - b * y)) := by
  refine le_of_mul_le_mul_left ?_ hb
  calc
    b * y ≤ Real.exp (b * y - 1) := by
      linarith [Real.add_one_le_exp (b * y - 1)]
    _ ≤ Real.exp (-(a - b * y) + Real.log (c * b)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = b * (c * Real.exp (-(a - b * y))) := by
      rw [Real.exp_add, Real.exp_log (mul_pos hc hb)]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00648.main := by
  intro A B K k _ hB hK₁ _ hk₁ _ h₁ h₂ y _
  have hK : 0 < K := by linarith
  have hBpos : 0 < B := (div_pos (by norm_num) hK).trans hB
  have hk : 0 < k := by linarith
  constructor
  · apply affine_exp_bound A B (K / 2) y hBpos (by positivity)
    rwa [show K / 2 * B = K * B / 2 by ring]
  · have h := affine_exp_bound (k * A) (k * B) 1 y (mul_pos hk hBpos) (by norm_num)
      (by simpa only [one_mul] using h₂)
    change y ≤ Real.exp (-k * (A - B * y))
    rw [show -k * (A - B * y) = -(k * A - k * B * y) by ring]
    simpa only [one_mul] using h
