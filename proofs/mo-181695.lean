import OMAStatements.S_mo_181695

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  classical
  intro E ι _ _ _ R S hs b eig he v μ δ hv hS t hd hg
  have hcoord (i : ι) :
      inner ℝ (b i) ((R - S) v) = (eig i - μ) * inner ℝ (b i) v := by
    rw [sub_apply, hS, inner_sub_right, ← hs.apply_clm,
      he i, real_inner_smul_left, real_inner_smul_right, sub_mul]
  have hsum : δ ^ 2 * (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) ≤ ‖(R - S) v‖ ^ 2 := by
    rw [Finset.mul_sum, ← b.sum_sq_inner_right]
    calc
      (∑ i ∈ t, δ ^ 2 * (inner ℝ (b i) v) ^ 2) ≤
          ∑ i ∈ t, (inner ℝ (b i) ((R - S) v)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hcoord, mul_pow]
        refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
        simpa only [abs_of_nonneg hd.le] using hg i hi
      _ ≤ ∑ i, (inner ℝ (b i) ((R - S) v)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t) fun i _ _ => sq_nonneg _
  apply (le_div_iff₀ hd).mpr
  calc
    Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) * δ =
        Real.sqrt (δ ^ 2 * ∑ i ∈ t, (inner ℝ (b i) v) ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hd.le, mul_comm]
    _ ≤ Real.sqrt (‖(R - S) v‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = ‖(R - S) v‖ := Real.sqrt_sq (norm_nonneg _)
    _ ≤ ‖R - S‖ := by simpa only [hv, mul_one] using (R - S).le_opNorm v
