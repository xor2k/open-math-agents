import OMAStatements.S_arxiv_1802_08750

open OMA.S_arxiv_1802_08750

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08750.main := by
  intro A B c₀ hA hAB hB hc
  apply csSup_le
  · refine ⟨_, ⟨(0, c₀), ?_, rfl⟩⟩
    exact ⟨le_rfl, (abs_of_pos hc).ge⟩
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩
  obtain ⟨hx, hy⟩ : 0 ≤ x ∧ c₀ ≤ |y| := hp
  have hBx : 0 ≤ B * x := mul_nonneg hB.le hx
  have hfactor : 0 < 1 + B * x := by linarith only [hBx]
  have hsqrt : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + |y| := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg hx (abs_nonneg y), ?_⟩
    nlinarith only [sq_abs y, mul_nonneg hx (abs_nonneg y)]
  have hcut : 1 ≤ (1 / c₀) * |y| := by
    calc
      1 = (1 / c₀) * c₀ := by field_simp
      _ ≤ (1 / c₀) * |y| := mul_le_mul_of_nonneg_left hy (by positivity)
  unfold spectralRatio
  apply (div_le_iff₀ (mul_pos hfactor (hc.trans_le hy))).2
  calc
    1 + A * Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 + B * x + A * |y| := by
      linarith only [mul_le_mul_of_nonneg_left hsqrt hA, mul_le_mul_of_nonneg_right hAB hx]
    _ ≤ (1 + B * x) * (1 + A * |y|) := by
      nlinarith only [mul_nonneg hBx (mul_nonneg hA (abs_nonneg y))]
    _ ≤ (1 + B * x) * ((A + 1 / c₀) * |y|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcut]) hfactor.le
    _ = (A + 1 / c₀) * ((1 + B * x) * |y|) := by ring
