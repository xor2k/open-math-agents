import OMAStatements.S_mo_497559

open Filter OMA.S_mo_497559

theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have hSingular : ∀ t : ℝ, Real.sin (t / 2) = 0 →
      Tendsto (fun k => fejer k t) atTop atTop := by
    intro t ht
    simpa only [fejer, if_pos ht] using (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨?_, hSingular, ?_⟩
  · intro t ht
    let c : ℝ := Real.sin (t / 2)
    have hUpper : Tendsto (fun k : ℕ => (1 / (k : ℝ)) * (1 / c ^ 2)) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / c ^ 2)
    refine tendsto_const_nhds.squeeze hUpper ?_ ?_
    · intro k
      simp only [fejer, if_neg ht]
      positivity
    · intro k
      simp only [fejer, if_neg ht, div_pow]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg c)) (by positivity)
  · rintro ⟨F, hF⟩
    exact not_tendsto_atTop_of_tendsto_nhds (hF 0) (hSingular 0 (by simp))
