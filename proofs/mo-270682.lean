import OMAStatements.S_mo_270682

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro K _ _ _ _ b hb hsmall
  rintro ⟨a, ha, hsum⟩
  obtain ⟨C, hC⟩ := ha.norm.bddAbove_range_of_cofinite
  have haC (i : ℤ) : ‖a i‖ ≤ C := hC ⟨i, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg (a 0)).trans (haC 0)
  have hlower (n : ℕ) : 1 ≤ C * ‖b‖ ^ n := by
    have hbound : ‖b ^ n‖ ≤ C * ‖(b ^ 2) ^ n‖ := by
      refine le_of_tendsto' (hsum n).norm fun s ↦ ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hC0 (norm_nonneg _)) fun i _ ↦ ?_
      rw [norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖a i‖ * ‖(OMA.S_mo_270682.coeffZ i n : K)‖ ≤ ‖a i‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _)
        _ = ‖a i‖ := mul_one _
        _ ≤ C := haC i
    simp only [norm_pow] at hbound
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, pow_two, ← mul_assoc] at hbound
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hb) n)
    simpa only [one_mul] using hbound
  have hlim : Tendsto (fun n : ℕ ↦ C * ‖b‖ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg b) hsmall).const_mul C
  exact (not_le_of_gt zero_lt_one) (ge_of_tendsto' hlim hlower)
