import OMAStatements.S_arxiv_2412_02666

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_02666.main := by
  intro x y hxy hgap
  let d := y - x
  have hd : 0 < d := sub_pos.mpr hxy
  let f (u : ℝ) := |Int.fract u - Int.fract (d + u)|
  let g (u : ℝ) := |u - Int.fract (d + u)|
  have hperiod : Function.Periodic f 1 := by
    intro u
    simp only [f, ← add_assoc, Int.fract_add_one]
  have hreflect : (∫ u in (0 : ℝ)..1, |Int.fract (x - u) - Int.fract (y - u)|) =
      ∫ u in (0 : ℝ)..1, f u := by
    calc
      _ = ∫ u in (0 : ℝ)..1, f (x - u) := by
        apply intervalIntegral.integral_congr
        intro u _
        simp only [f, show y - u = d + (x - u) by dsimp [d]; ring]
      _ = ∫ u in x - 1..x, f u := by
        rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      _ = ∫ u in (0 : ℝ)..1, f u := by
        simpa only [sub_add_cancel, zero_add] using hperiod.intervalIntegral_add_eq (x - 1) 0
  have hconvert : (∫ u in (0 : ℝ)..1, f u) = ∫ u in (0 : ℝ)..1, g u := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    simp only [f, g, Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
  have hlo : (0 : ℝ) ≤ 1 - d := sub_nonneg.mpr hgap.le
  have hhi : 1 - d ≤ 1 := sub_le_self _ hd.le
  have hleft : EqOn g (fun _ => d) (Ioo 0 (1 - d)) := by
    intro u hu
    have hfract : Int.fract (d + u) = d + u :=
      Int.fract_eq_self.mpr ⟨add_nonneg hd.le hu.1.le, by linarith [hu.2]⟩
    change |u - Int.fract (d + u)| = d
    rw [hfract, show u - (d + u) = -d by ring, abs_neg, abs_of_pos hd]
  have hright : EqOn g (fun _ => 1 - d) (Ioo (1 - d) 1) := by
    intro u hu
    have hfract : Int.fract (d + u - 1) = d + u - 1 :=
      Int.fract_eq_self.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    change |u - Int.fract (d + u)| = 1 - d
    rw [← Int.fract_sub_one (d + u), hfract, show u - (d + u - 1) = 1 - d by ring,
      abs_of_nonneg hlo]
  have hsplit : (∫ u in (0 : ℝ)..1, g u) = 2 * d * (1 - d) := by
    have hleftInt : IntervalIntegrable g volume 0 (1 - d) := by
      rw [intervalIntegrable_congr_uIoo (uIoo_of_le hlo ▸ hleft)]
      exact intervalIntegrable_const
    have hrightInt : IntervalIntegrable g volume (1 - d) 1 := by
      rw [intervalIntegrable_congr_uIoo (uIoo_of_le hhi ▸ hright)]
      exact intervalIntegrable_const
    rw [← intervalIntegral.integral_add_adjacent_intervals hleftInt hrightInt,
      intervalIntegral.integral_congr_Ioo_of_le hlo hleft,
      intervalIntegral.integral_congr_Ioo_of_le hhi hright,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have heq := hreflect.trans hconvert
  refine ⟨heq, hsplit, ?_⟩
  rw [heq, hsplit]
  exact mul_le_of_le_one_right (mul_nonneg zero_le_two hd.le) hhi
