import OMAStatements.S_mo_306963

open Real OMA.S_mo_306963

theorem OMA.solution : type_of% @OMA.S_mo_306963.main := by
  intro n _ p hp
  have diameter_iff (q : V n) : pd p q = π / 2 ↔ inner ℝ p q = 0 := by
    rw [pd, arccos_eq_pi_div_two, abs_eq_zero]
  refine ⟨?_, ?_⟩
  · ext q
    simp only [Set.mem_ofPred_eq, diameter_iff]
  · intro q hq hdiam
    have hpq := (diameter_iff q).mp hdiam
    have hqp : inner ℝ q p = 0 := (real_inner_comm p q).trans hpq
    have hpp : inner ℝ p p = 1 := inner_self_eq_one_of_norm_eq_one hp
    have hqq : inner ℝ q q = 1 := inner_self_eq_one_of_norm_eq_one hq
    have inner_arc (s t : ℝ) : inner ℝ (arc p q s) (arc p q t) = cos (t - s) := by
      simp only [arc, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hpp, hqq, hpq, hqp, mul_zero, mul_one, add_zero, zero_add]
      rw [cos_sub]
    refine ⟨by simp [arc], by simp [arc], ?_, ?_, ?_⟩
    · intro t
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      simpa only [real_inner_self_eq_norm_sq, sub_self, cos_zero, one_pow] using inner_arc t t
    · intro s t hs hst ht
      have hnonneg : 0 ≤ t - s := sub_nonneg.mpr hst
      have hupper : t - s ≤ π / 2 := (sub_le_self t hs).trans ht
      rw [pd, inner_arc, abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hupper⟩)]
      exact arccos_cos hnonneg (hupper.trans (by linarith [pi_pos]))
    · intro t ht
      exact (arccos_le_pi_div_two.mpr (abs_nonneg _)).trans_lt ht
