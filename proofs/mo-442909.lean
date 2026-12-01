import OMAStatements.S_mo_442909

theorem OMA.solution : type_of% @OMA.S_mo_442909.main := by
  intro p hp Γ₀ _ v hv hopen
  have hunit {x : ℤ_[p]} (hx : IsUnit x) : v x = 1 := by
    obtain ⟨u, rfl⟩ := hx
    refine le_antisymm (hv _) ?_
    calc
      1 = v (u : ℤ_[p]) * v (↑u⁻¹ : ℤ_[p]) := by rw [← map_mul, Units.mul_inv, map_one]
      _ ≤ v (u : ℤ_[p]) * 1 := mul_le_mul_of_nonneg_left (hv _) zero_le
      _ = v (u : ℤ_[p]) := mul_one _
  have hprime_lt : v (p : ℤ_[p]) < 1 := by
    refine lt_of_le_of_ne (hv _) ?_
    intro heq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    have hmem : (p : ℤ_[p]) ^ n ∈ Metric.ball 0 ε := by
      simpa only [Metric.mem_ball, dist_zero_right, PadicInt.norm_p_pow] using hn
    have hlt : v ((p : ℤ_[p]) ^ n) < 1 := hball hmem
    simp [heq] at hlt
  by_cases hprime_zero : v (p : ℤ_[p]) = 0
  · right
    classical
    have hvalue (x : ℤ_[p]) : v x = if IsUnit x then 1 else 0 := by
      by_cases hx : IsUnit x
      · simp [hx, hunit hx]
      · obtain ⟨z, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hx)
        simp [hx, map_mul, hprime_zero]
    intro x y
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;> simp [hvalue, hx, hy]
  · left
    have hprime_pos : 0 < v (p : ℤ_[p]) := lt_of_le_of_ne zero_le (Ne.symm hprime_zero)
    have hnorm_prime_pos : 0 < ‖(p : ℤ_[p])‖ := by
      rw [PadicInt.norm_p]
      exact inv_pos.mpr (by exact_mod_cast hp.out.pos)
    have hnorm_prime_lt : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p, inv_lt_one₀ (by exact_mod_cast hp.out.pos)]
      exact_mod_cast hp.out.one_lt
    have hvalue {x : ℤ_[p]} (hx : x ≠ 0) : v x = v (p : ℤ_[p]) ^ x.valuation := by
      simpa only [map_mul, map_pow, hunit (PadicInt.unitCoeff hx).isUnit, one_mul] using
        congrArg v (PadicInt.unitCoeff_spec hx)
    have hnorm {x : ℤ_[p]} (hx : x ≠ 0) : ‖x‖ = ‖(p : ℤ_[p])‖ ^ x.valuation := by
      simpa only [norm_mul, norm_pow, PadicInt.norm_units, one_mul] using
        congrArg norm (PadicInt.unitCoeff_spec hx)
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy, hx, hvalue hx, pow_ne_zero _ hprime_zero]
    rw [hvalue hx, hvalue hy, hnorm hx, hnorm hy,
      pow_le_pow_iff_right_of_lt_one₀ hprime_pos hprime_lt,
      pow_le_pow_iff_right_of_lt_one₀ hnorm_prime_pos hnorm_prime_lt]
