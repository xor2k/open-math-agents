import OMAStatements.S_mo_68500

theorem OMA.solution : type_of% @OMA.S_mo_68500.main := by
  intro R M N _ _ _ _ _ _ σ p n B φM φN hσ hp hB
  have hpn : (p : R) ^ n ≠ 0 := pow_ne_zero n hp
  refine ⟨?_, ?_⟩
  · intro hnd x hx
    apply hnd
    intro y
    have h := hB x y
    rw [hx, map_zero, LinearMap.zero_apply] at h
    have h2 : σ (B x y) = 0 := by
      rcases mul_eq_zero.mp h.symm with h3 | h3
      · exact absurd h3 hpn
      · exact h3
    exact hσ (by rw [h2, map_zero])
  · intro x y a b hx hy hne hfix
    have h := hB x y
    rw [hx, hy, hfix] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have h2 : (a * b) * B x y = (p : R) ^ n * B x y := by
      rw [← h]
      ring
    exact mul_right_cancel₀ hne h2
