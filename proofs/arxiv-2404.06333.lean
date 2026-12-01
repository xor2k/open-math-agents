import OMAStatements.S_arxiv_2404_06333

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ ι C
  have hcancel : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    calc
      _ = Δ ^ (1 + (-16) + 15 : ℤ) := by
        rw [zpow_add₀ hΔ, zpow_add₀ hΔ, zpow_one]
      _ = 1 := by norm_num
  let f : PowerSeries ℚ := PowerSeries.C (1 / 12) + PowerSeries.X * a
  have hproduct :
      C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) * ι f * C 8 * Δ ^ (15 : ℤ) =
        ι (PowerSeries.C (1 / 2) * PowerSeries.C (k : ℚ) * f * PowerSeries.C 8) := by
    calc
      _ = (C (1 / 2) * C (k : ℚ) * ι f * C 8) * (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) := by
        ac_rfl
      _ = _ := by
        rw [hcancel, mul_one]
        unfold C
        simp only [RingHom.comp_apply, map_mul]
  change (C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) * ι f * C 8 * Δ ^ (15 : ℤ)).coeff 0 = _
  rw [hproduct]
  change (HahnSeries.ofPowerSeries ℤ ℚ _).coeff ((0 : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [f, map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    zero_mul, add_zero]
  ring
