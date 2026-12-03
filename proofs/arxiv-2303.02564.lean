import OMAStatements.S_arxiv_2303_02564

open OMA.S_arxiv_2303_02564

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα_mem
  have hα : 0 < α := hα_mem.1
  have hgrading : 0 < grading := by norm_num [grading]
  refine ⟨grading / β / α * (3 : ℝ) ^ α, ?_, ?_⟩
  · exact mul_pos (div_pos (div_pos hgrading hβ) hα)
      (Real.rpow_pos_of_pos (by norm_num) α)
  intro N ε hN _ hε hεmesh _ _
  let d : ℝ := (N : ℝ)⁻¹
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNreal
  have hd : 0 < d := inv_pos.mpr hNpos
  have hd_one : d ≤ 1 := by
    change (N : ℝ)⁻¹ ≤ 1
    rw [← one_div, div_le_iff₀ hNpos, one_mul]
    exact hNreal
  have hεd : ε ≤ d := hεmesh
  have hε_one : ε ≤ 1 := hεd.trans hd_one
  let r : ℝ := ε + 2 * (1 - ε) * d
  have hr : 0 < r :=
    add_pos_of_pos_of_nonneg hε
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hε_one)) hd.le)
  have hr_bound : r ≤ 3 * d := by
    change ε + 2 * (1 - ε) * d ≤ 3 * d
    nlinarith only [hεd, mul_nonneg hε.le hd.le]
  have hlog : Real.log (r / ε) ≤ ((3 * d) / ε) ^ α / α := by
    have hpos : 0 < (3 * d) / ε := div_pos (mul_pos (by norm_num) hd) hε
    calc
      Real.log (r / ε) ≤ Real.log ((3 * d) / ε) :=
        Real.log_le_log (div_pos hr hε) (div_le_div_of_nonneg_right hr_bound hε.le)
      _ ≤ ((3 * d) / ε) ^ α / α := by
        apply (le_div_iff₀ hα).2
        rw [mul_comm (Real.log ((3 * d) / ε)) α, ← Real.log_rpow hpos α]
        exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos α)).trans
          (sub_le_self _ zero_le_one)
  have hfirst : 1 - 2 * (1 - ε) * (1 / 2 : ℝ) = ε := by ring
  have hsecond : 1 - 2 * (1 - ε) * (1 / 2 - d) = r := by
    change 1 - 2 * (1 - ε) * (1 / 2 - d) = ε + 2 * (1 - ε) * d
    ring
  have hscale : 0 ≤ grading * ε / β := (div_pos (mul_pos hgrading hε) hβ).le
  have hεpow : ε ^ (1 - α) = ε * (ε⁻¹) ^ α := by
    simp only [Real.rpow_sub hε, Real.rpow_one, Real.inv_rpow hε.le, div_eq_mul_inv]
  have hdpow : d ^ α = (N : ℝ) ^ (-α) :=
    (Real.rpow_neg_eq_inv_rpow (N : ℝ) α).symm
  change xLayer ε β (1 / 2) - xLayer ε β (1 / 2 - d) ≤ _
  calc
    _ = grading * ε / β * Real.log (r / ε) := by
      simp only [xLayer, hfirst, hsecond, Real.log_div hr.ne' hε.ne']
      ring
    _ ≤ grading * ε / β * (((3 * d) / ε) ^ α / α) :=
      mul_le_mul_of_nonneg_left hlog hscale
    _ = grading / β / α * (3 : ℝ) ^ α * ε ^ (1 - α) * (N : ℝ) ^ (-α) := by
      rw [div_eq_mul_inv (3 * d) ε,
        Real.mul_rpow (mul_nonneg (by norm_num) hd.le) (inv_nonneg.mpr hε.le),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hd.le, hdpow, hεpow]
      simp only [div_eq_mul_inv]
      ring
