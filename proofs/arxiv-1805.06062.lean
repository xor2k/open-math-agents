import OMAStatements.S_arxiv_1805_06062

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06062.main := by
  intro n₁ d₁ n₂ d₂ p q hd₁ hd₂ hq
  have hdecomp :
      n₂ * q - d₂ * p =
        (q / d₁) * (n₂ * d₁ - n₁ * d₂) + (d₂ / d₁) * (n₁ * q - d₁ * p) := by
    field_simp [hd₁.ne']
    ring
  have hbound :
      |n₂ * q - d₂ * p| ≤
        (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| := by
    rw [hdecomp]
    simpa only [abs_mul, abs_of_nonneg (div_nonneg hq.le hd₁.le),
      abs_of_nonneg (div_nonneg hd₂.le hd₁.le)] using abs_add_le
        ((q / d₁) * (n₂ * d₁ - n₁ * d₂)) ((d₂ / d₁) * (n₁ * q - d₁ * p))
  refine ⟨hbound, ?_⟩
  intro hdet hinter hq_le
  rw [hdet, mul_one] at hbound
  have hratio : q / d₁ ≤ 1 := (div_le_iff₀ hd₁).2 (by simpa only [one_mul] using hq_le)
  have hinter_scaled : (d₂ / d₁) * |n₁ * q - d₁ * p| ≤ d₂ := calc
    _ ≤ (d₂ / d₁) * d₁ := mul_le_mul_of_nonneg_left hinter (div_nonneg hd₂.le hd₁.le)
    _ = d₂ := div_mul_cancel₀ d₂ hd₁.ne'
  exact hbound.trans (add_le_add hratio hinter_scaled)
