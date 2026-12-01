import OMAStatements.S_arxiv_2609_12311

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12311.main := by
  intro E V _ _ R coord coord_inj inverted add_mem smul_mem signs W _ _
    A totalDegree ground shift cutoff nice inhabitedCutoff v hv hnegv
  obtain ⟨r, hr, hAr⟩ := hv
  obtain ⟨q, hq, hAq⟩ := hnegv
  obtain ⟨s, hsR, hsDegree⟩ := inhabitedCutoff
  have hsumImage : A (r + q) = 0 := by
    rw [map_add, hAr, hAq, add_neg_cancel]
  have hsum : r + q = 0 := by
    by_contra hne
    have hnorm : 0 < ‖r + q‖ := norm_pos_iff.mpr hne
    obtain ⟨B, hB, hBall⟩ := nice.subset_ball_lt 0 s
    let t := B / ‖r + q‖
    have ht : 0 ≤ t := div_nonneg hB.le hnorm.le
    have hRay : s + t • (r + q) ∈
        {x : V | x - ground ∈ R ∧ totalDegree (A x) + shift ≤ cutoff} := by
      refine ⟨?_, ?_⟩
      · rw [add_sub_right_comm]
        exact add_mem hsR (smul_mem t ht (add_mem hr hq))
      · simpa only [map_add, map_smul, hsumImage, smul_zero, add_zero] using hsDegree
    have hDist := Metric.mem_ball.mp (hBall hRay)
    rw [dist_eq_norm, add_comm s, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht, div_mul_cancel₀ B hnorm.ne'] at hDist
    exact (lt_irrefl B) hDist
  have hrZero : r = 0 := by
    apply coord_inj
    funext e
    have hCoord := congrArg (fun x : V => coord x e) hsum
    simp only [map_add, Pi.add_apply, map_zero, Pi.zero_apply] at hCoord ⊢
    have hrSign := signs r hr e
    have hqSign := signs q hq e
    cases hInv : inverted e <;> simp [hInv] at hrSign hqSign <;> linarith
  simpa only [hrZero, map_zero] using hAr.symm
