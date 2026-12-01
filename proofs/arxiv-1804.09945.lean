import OMAStatements.S_arxiv_1804_09945

open OMA.S_arxiv_1804_09945 (strainMap)

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_09945.main := by
  intro p hp
  have square_norm (n : ℕ) (μ : ℝ) (ξ : EuclideanSpace ℝ (Fin n × Fin n))
      (hbase : 0 ≤ μ + ‖ξ‖ ^ 2) :
      ‖strainMap p μ ξ‖ ^ 2 = (μ + ‖ξ‖ ^ 2) ^ (p / 2 - 1) * ‖ξ‖ ^ 2 := by
    have hexponent : (p - 2) / 4 * 2 = p / 2 - 1 := by ring
    rw [strainMap, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hbase _), mul_pow,
      ← Real.rpow_two ((μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 4)), ← Real.rpow_mul hbase, hexponent]
  have factor_energy (a : ℝ) (ha : 0 < a) : a ^ (p / 2) = a ^ (p / 2 - 1) * a := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  constructor
  · intro n ξ
    by_cases hξ : ξ = 0
    · subst ξ
      simp [strainMap, Real.zero_rpow (show p ≠ 0 by linarith)]
    · calc
        ‖strainMap p 0 ξ‖ ^ 2 = (‖ξ‖ ^ 2) ^ (p / 2 - 1) * ‖ξ‖ ^ 2 := by
          simpa only [zero_add] using square_norm n 0 ξ (by positivity)
        _ = (‖ξ‖ ^ 2) ^ (p / 2) := (factor_energy _ (sq_pos_of_pos (norm_pos_iff.mpr hξ))).symm
        _ = ‖ξ‖ ^ p := by
          have hexponent : 2 * (p / 2) = p := by ring
          rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ), hexponent]
  · let c : ℝ := max 2 ((2 : ℝ) ^ (p / 2))
    have hc_two : 2 ≤ c := le_max_left _ _
    have hc_pow : (2 : ℝ) ^ (p / 2) ≤ c := le_max_right _ _
    have hc : 0 < c := lt_of_lt_of_le (by norm_num) hc_two
    refine ⟨c, hc, ?_⟩
    intro n μ hμ ξ
    set a : ℝ := μ + ‖ξ‖ ^ 2 with ha
    have ha_pos : 0 < a := by rw [ha]; positivity
    have hweight : 0 ≤ a ^ (p / 2 - 1) := Real.rpow_nonneg ha_pos.le _
    have hnorm : ‖strainMap p μ ξ‖ ^ 2 = a ^ (p / 2 - 1) * ‖ξ‖ ^ 2 :=
      square_norm n μ ξ ha_pos.le
    have henergy : a ^ (p / 2) = ‖strainMap p μ ξ‖ ^ 2 + μ * a ^ (p / 2 - 1) := by
      rw [factor_energy a ha_pos, hnorm, ha]
      ring
    refine ⟨?_, henergy, ?_⟩
    · rw [henergy]
      exact le_add_of_nonneg_right (mul_nonneg hμ.le hweight)
    · have hμ_pow : 0 ≤ μ ^ (p / 2) := Real.rpow_nonneg hμ.le _
      by_cases h : ‖ξ‖ ^ 2 ≤ μ
      · have ha_le : a ≤ 2 * μ := by rw [ha]; linarith
        calc
          a ^ (p / 2) ≤ (2 * μ) ^ (p / 2) :=
            Real.rpow_le_rpow ha_pos.le ha_le (by linarith)
          _ = (2 : ℝ) ^ (p / 2) * μ ^ (p / 2) := Real.mul_rpow (by norm_num) hμ.le
          _ ≤ c * μ ^ (p / 2) := mul_le_mul_of_nonneg_right hc_pow hμ_pow
          _ ≤ c * ‖strainMap p μ ξ‖ ^ 2 + c * μ ^ (p / 2) :=
            le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _))
      · have ha_le : a ≤ 2 * ‖ξ‖ ^ 2 := by rw [ha]; linarith
        calc
          a ^ (p / 2) = a ^ (p / 2 - 1) * a := factor_energy a ha_pos
          _ ≤ a ^ (p / 2 - 1) * (2 * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left ha_le hweight
          _ = 2 * ‖strainMap p μ ξ‖ ^ 2 := by rw [hnorm]; ring
          _ ≤ c * ‖strainMap p μ ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hc_two (sq_nonneg _)
          _ ≤ c * ‖strainMap p μ ξ‖ ^ 2 + c * μ ^ (p / 2) :=
            le_add_of_nonneg_right (mul_nonneg hc.le hμ_pow)
