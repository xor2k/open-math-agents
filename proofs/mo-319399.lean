import OMAStatements.S_mo_319399

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  constructor
  · intro K f lam h
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    have h01 : IntervalIntegrable (fun s => K s x * f s) volume 0 1 :=
      (h x hx).mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
        exact Icc_subset_Icc le_rfl (by norm_num))
    have h14 : IntervalIntegrable (fun s => K s x * f s) volume 1 4 :=
      (h x hx).mono_set (by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
        exact Icc_subset_Icc (by norm_num) le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h01 h14, mul_add, ← add_assoc,
      add_eq_zero_iff_eq_neg, neg_mul]
  · -- On [1, 4], f is the derivative of (s - 1)^2 * (s - 4), which vanishes at both ends.
    let f : ℝ → ℝ := fun s => 3 * max (s - 1) 0 * (s - 3)
    have hf : Continuous f := by
      dsimp [f]
      fun_prop
    have hzero (s : ℝ) (hs : s ≤ 1) : f s = 0 := by
      simp [f, max_eq_right (sub_nonpos.mpr hs)]
    have hintegral01 : (∫ s in (0 : ℝ)..1, f s) = 0 := by
      calc
        (∫ s in (0 : ℝ)..1, f s) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
          exact hzero s hs.2
        _ = 0 := by simp
    have hintegral14 : (∫ s in (1 : ℝ)..4, f s) = 0 := by
      have hd (s : ℝ) (hs : s ∈ uIcc (1 : ℝ) 4) :
          HasDerivAt (fun t : ℝ => (t - 1) ^ 2 * (t - 4)) (f s) s := by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hs
        rw [show f s = 3 * (s - 1) * (s - 3) by
          simp [f, max_eq_left (sub_nonneg.mpr hs.1)]]
        convert (((hasDerivAt_id' s).sub_const 1).pow 2).mul
          ((hasDerivAt_id' s).sub_const 4) using 1 <;>
          first | rfl | (norm_num [Pi.pow_apply]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable 1 4)]
      norm_num
    refine ⟨f, hf, by norm_num [f], ?_⟩
    intro lam x hx
    rw [hzero x hx.2.le]
    simp only [one_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 4), hintegral01, hintegral14]
    simp
