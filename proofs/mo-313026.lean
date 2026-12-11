import OMAStatements.S_mo_313026

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh hu huh hDuh hweak hgal mesh C K hmesh hC hK hdual w hw hDw lift hlift
  have orth : ∀ v ∈ S, D v = 0 → inner ℝ (grad (u - uh)) (grad v) = 0 := by
    intro v hv hDv
    rw [map_sub, inner_sub_left, hweak v hDv, hgal v hv hDv, sub_self]
  have hE : ‖grad (u-uh)‖ ≤ ‖grad (u-w)‖ := by
    have hv : uh - w ∈ S := S.sub_mem huh hw
    have hDv : D (uh - w) = 0 := by rw [map_sub, hDuh, hDw, sub_self]
    have h0 := orth _ hv hDv
    have e1 : u - w = (u - uh) + (uh - w) := by abel
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [← map_add, ← e1] at hsq
    nlinarith [norm_nonneg (grad (u-uh)), norm_nonneg (grad (u-w)), mul_self_nonneg ‖grad (uh-w)‖]
  refine ⟨hE, ?_⟩
  obtain ⟨z, hDz, hz, hzK, zh, hzhS, hDzh, hzC⟩ := hdual (val (u - uh))
  set q := val (u - uh) with hq
  have he0 : D (u - uh - lift) = 0 := by rw [map_sub, map_sub, hu, hDuh, hlift, sub_self]
  have h1 := hz _ he0
  have h2 := orth zh hzhS hDzh
  have g1 : grad (u - uh - lift) = grad (u-uh) - grad lift := map_sub _ _ _
  have g2 : val (u - uh - lift) = q - val lift := map_sub _ _ _
  have g3 : grad (z - zh) = grad z - grad zh := map_sub _ _ _
  rw [g1, g2, inner_sub_left, inner_sub_left] at h1
  have key : ‖q‖ * ‖q‖ = inner ℝ (grad (u-uh)) (grad (z - zh)) - inner ℝ (grad lift) (grad z) + inner ℝ (val lift) q := by
    rw [g3, inner_sub_right, h2, ← real_inner_self_eq_norm_mul_norm]
    linarith
  have b1 := real_inner_le_norm (grad (u-uh)) (grad (z - zh))
  have b2 := abs_real_inner_le_norm (grad lift) (grad z)
  have b3 := real_inner_le_norm (val lift) q
  have b2' := neg_le_of_abs_le b2
  have c1 : ‖grad (u-uh)‖ * ‖grad (z - zh)‖ ≤ ‖grad (u-w)‖ * (C * mesh * ‖q‖) :=
    mul_le_mul hE hzC (norm_nonneg _) (norm_nonneg _)
  have c2 : ‖grad lift‖ * ‖grad z‖ ≤ ‖grad lift‖ * (K * ‖q‖) :=
    mul_le_mul_of_nonneg_left hzK (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg q) with h0 | hpos
  · rw [← h0]
    have : 0 ≤ C * mesh := mul_nonneg hC hmesh.le
    positivity
  · have : ‖q‖ * ‖q‖ ≤ (C * mesh * ‖grad (u - w)‖ + ‖val lift‖ + K * ‖grad lift‖) * ‖q‖ := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos
