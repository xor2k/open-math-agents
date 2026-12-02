import OMAStatements.S_mo_304936

open Set MeasureTheory Real OMA.S_mo_304936

private theorem bound_const (σ T k : ℝ) (Ω : Set ℝ) :
    Bound σ Ω T (fun _ _ => k) |k| := by
  refine ⟨abs_nonneg _, fun _ _ _ _ => le_rfl, ?_⟩
  intro t ht s hs x hx y hy
  simp only [sub_self, abs_zero]
  positivity

/-- The initial-data term retains the jump of the spatial indicator. -/
private theorem op_indicator (t x : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    op 1 (Ioo 0 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1)
        (fun _ _ => 0) t x =
      exp (-(t * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)) := by
  simp [op, kernel, Set.indicator_of_mem ht, intervalIntegral.integral_const, smul_eq_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304936.main) := by
  intro h
  have hmap := (h (1 / 2) 1 (Ioo (-1) 1) (Ioo 0 1)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1)
    (by norm_num) zero_lt_one isOpen_Ioo (Metric.isBounded_Ioo _ _)
    (fun _ hx => ⟨lt_trans (by norm_num) hx.1, hx.2⟩)
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv | hv | hv | hv <;>
        subst v <;> exact ⟨_, bound_const _ _ _ _⟩)
    ⟨1, zero_lt_one, fun _ _ _ _ => le_rfl⟩
    ⟨_, bound_const _ _ _ _⟩).1
  obtain ⟨M, hM⟩ := hmap (fun _ _ => 0) ⟨_, bound_const _ _ _ _⟩
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht' : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le⟩
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  let gap : ℝ := 1 - exp (-(1 / 2 : ℝ))
  have hgap : 0 < gap := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hgap' : gap < 1 := sub_lt_self _ (exp_pos _)
  let r : ℝ := gap / (M + 1)
  have hden : 0 < M + 1 := by linarith [hM.1]
  have hr : 0 < r := div_pos hgap hden
  have hr' : r < 1 := (div_lt_iff₀ hden).2 (by linarith [hM.1])
  have hx : r ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hr, by nlinarith [mul_pos hr (sub_pos.mpr hr')]⟩
  have hquot := hM.2.2 _ ht _ ht _ hzero _ ⟨lt_trans (by norm_num) hx.1, hx.2⟩
  rw [op_indicator _ _ ht', op_indicator _ _ ht'] at hquot
  have hz : (0 : ℝ) ∉ Ioo 0 1 := by simp
  simp only [Set.indicator_of_notMem hz, Set.indicator_of_mem hx, mul_zero, neg_zero,
    exp_zero, mul_one, zero_sub, abs_neg, abs_of_pos hx.1, sub_self, abs_zero,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) / 2 ≠ 0), add_zero] at hquot
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le] at hquot
  change |gap| ≤ M * r at hquot
  rw [abs_of_pos hgap] at hquot
  have heq : r * (M + 1) = gap := (div_mul_cancel₀ gap hden.ne')
  nlinarith
