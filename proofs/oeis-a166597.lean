import OMAStatements.S_oeis_a166597

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166597.main) := by
  intro h
  have hgap : OMA.S_oeis_a166597.Gap 2 3 := by
    refine ⟨Nat.prime_two, Nat.prime_three, by decide, ?_⟩
    intro r hr₂ hr₃
    omega
  have hbound := (h.2.2 2 3 (by decide) hgap).2
  simp only [show (3 : ℕ) - 2 = 1 by decide, Nat.cast_one, Nat.cast_ofNat] at hbound
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 9 * Real.log 2 < Real.log 31397 := by
    have hpow := Real.log_lt_log (x := (2 : ℝ)^9) (y := 31397)
      (by norm_num) (by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hpow
  have hlogLarge : 0 < Real.log 31397 := Real.log_pos (by norm_num)
  have hsquare := (sq_lt_sq₀ (by positivity : 0 ≤ 9 * Real.log 2)
    hlogLarge.le).mpr hlog
  have hcross := (div_le_div_iff₀ (pow_pos hlog₂ 2) (pow_pos hlogLarge 2)).mp hbound
  nlinarith [sq_nonneg (Real.log 2)]
