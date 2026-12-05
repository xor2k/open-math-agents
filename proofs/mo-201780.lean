import OMAStatements.S_mo_201780

open OMA.S_mo_201780

private lemma factor_pos (x : ℝ) : 0 < (x - 4)^2 + 6 := by
  linarith [sq_nonneg (x - 4)]

private lemma g_nonpos {x : ℝ} (hx : x ≤ 0) : g x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg hx (factor_pos x).le

private lemma feasible_iff (x : ℝ) : feasible x ↔ -1 ≤ x ∧ x ≤ 0 := by
  constructor
  · rintro ⟨hl, hg⟩
    refine ⟨hl, le_of_not_gt fun hx => ?_⟩
    exact (not_lt_of_ge hg) (mul_pos hx (factor_pos x))
  · rintro ⟨hl, hx⟩
    exact ⟨hl, g_nonpos hx⟩

private lemma penalized_of_nonpos {x : ℝ} (hx : x ≤ 0) : penalized x = -x := by
  simp [penalized, max_eq_left (g_nonpos hx)]

private lemma penalized_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    penalized x = x * ((x - 4)^2 + 5) := by
  have hg : 0 ≤ g x := mul_nonneg hx (factor_pos x).le
  rw [penalized, max_eq_right hg, g]
  ring

private lemma penalized_zero : penalized 0 = 0 := by
  norm_num [penalized, g]

private lemma penalized_pos {x : ℝ} (hx : x ≠ 0) : 0 < penalized x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [penalized_of_nonpos h.le]
    exact neg_pos.mpr h
  · rw [penalized_of_nonneg h.le]
    exact mul_pos h (by linarith [sq_nonneg (x - 4)])

theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  have hf0 : feasible 0 := (feasible_iff 0).2 ⟨by norm_num, le_rfl⟩
  have h0 : -(1 : ℝ) ≤ 0 := by norm_num
  have hOriginal (x : ℝ) : GlobalMin (fun t => -t) feasible x ↔ x = 0 := by
    constructor
    · rintro ⟨hx, hmin⟩
      exact le_antisymm ((feasible_iff x).1 hx).2 (by simpa using hmin 0 hf0)
    · rintro rfl
      exact ⟨hf0, fun y hy => by simpa using ((feasible_iff y).1 hy).2⟩
  have hPenalized (x : ℝ) :
      GlobalMin penalized (fun t => -1 ≤ t) x ↔ x = 0 := by
    constructor
    · rintro ⟨_, hmin⟩
      by_contra hx
      apply not_lt_of_ge (hmin 0 h0)
      simpa only [penalized_zero] using penalized_pos hx
    · rintro rfl
      refine ⟨h0, fun y _ => ?_⟩
      by_cases hy : y = 0
      · simp [hy]
      · rw [penalized_zero]
        exact (penalized_pos hy).le
  refine ⟨?_, fun x => (hOriginal x).trans (hPenalized x).symm, ?_⟩
  · rintro x ⟨hx, ε, hε, hmin⟩
    apply (hOriginal x).2
    have ⟨hl, hu⟩ := (feasible_iff x).1 hx
    by_contra hne
    have hx0 : x < 0 := lt_of_le_of_ne hu hne
    let y := min 0 (x + ε / 2)
    have hxy : x < y := lt_min hx0 (by linarith)
    have hy : feasible y := (feasible_iff y).2 ⟨hl.trans hxy.le, min_le_left _ _⟩
    have hy_upper : y ≤ x + ε / 2 := min_le_right _ _
    have hy_dist : |y - x| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)]
      linarith
    have hle := hmin y hy hy_dist
    change -x ≤ -y at hle
    linarith
  · refine ⟨3, by norm_num, ?_, 1, by norm_num, ?_⟩
    · intro h
      have heq := (hPenalized 3).1 h
      norm_num at heq
    · intro y _ hne hdist
      have hy : 2 < y := by linarith [(abs_lt.mp hdist).1]
      have hy0 : 0 ≤ y := by linarith
      have h3 : (0 : ℝ) ≤ 3 := by norm_num
      have hfactor : penalized y - penalized 3 = (y - 3)^2 * (y - 2) := by
        rw [penalized_of_nonneg hy0, penalized_of_nonneg h3]
        ring
      apply sub_pos.mp
      rw [hfactor]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sub_pos.mpr hy)
