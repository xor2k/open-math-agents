import OMAStatements.S_arxiv_2608_09327

open OMA.S_arxiv_2608_09327

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hconc : ConcaveOn ℝ Set.univ (margin (d := d)) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hnorm : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        using norm_add_le (a • x.1) (b • y.1)
    change a • (x.2 - ‖x.1‖) + b • (y.2 - ‖y.1‖) ≤
      (a • x.2 + b • y.2) - ‖a • x.1 + b • y.1‖
    simp only [smul_eq_mul, mul_sub]
    linarith only [hnorm]
  refine ⟨hconc, ?_, ?_⟩
  · have hdensity : Continuous (fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => U.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) 0).comp continuous_fst
    have hmargin : Continuous (margin (d := d)) := by
      unfold margin
      exact continuous_snd.sub (continuous_norm.comp continuous_fst)
    have hzero : Continuous (fun _ : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => (0 : ℝ)) :=
      continuous_const
    exact (isOpen_lt hzero hdensity).inter (isOpen_lt hzero hmargin)
  · intro x hx y hy a b ha hb hab
    change 0 < x.1 0 ∧ 0 < margin x at hx
    change 0 < y.1 0 ∧ 0 < margin y at hy
    change 0 < (a • x + b • y).1 0 ∧ 0 < margin (a • x + b • y)
    have hpositive {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < a * r + b * s := by
      rcases eq_or_lt_of_le ha with ha0 | ha'
      · have hb' : 0 < b := by linarith only [ha0, hab]
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha hr.le) (mul_pos hb' hs)
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hr) (mul_nonneg hb hs.le)
    constructor
    · change 0 < a • (x.1 0) + b • (y.1 0)
      simpa only [smul_eq_mul] using hpositive hx.1 hy.1
    · have hp : 0 < a • margin x + b • margin y := by
        simpa only [smul_eq_mul] using hpositive hx.2 hy.2
      exact hp.trans_le (hconc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
