import OMAStatements.S_mo_386490
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  have hp0 : 0 < p := by linarith
  have hq : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hq0 : 0 ≤ 1 / p := by positivity
  have hf : Continuous (fun x : ℝ => min |x| 1) := by fun_prop
  refine ⟨Measure.dirac (1/2 : ℝ), Measure.dirac 0, fun x => min |x| 1,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h1 : |min |x| 1 - min |y| 1| ≤ max (|(|x| - |y|)|) (|(1:ℝ) - 1|) :=
      abs_min_sub_min_le_max _ _ _ _
    have h2 : |(|x| - |y|)| ≤ dist x y := by
      rw [Real.dist_eq]; exact abs_abs_sub_abs_le_abs_sub x y
    have h3 : |min |x| 1 - min |y| 1| ≤ dist x y := by
      refine h1.trans ?_
      simp only [sub_self, abs_zero]
      exact max_le h2 dist_nonneg
    have h4 : |min |x| 1 - min |y| 1| ≤ 1 := by
      have a1 : 0 ≤ min |x| 1 := le_min (abs_nonneg _) zero_le_one
      have a2 : 0 ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
      have b1 : min |x| 1 ≤ 1 := min_le_right _ _
      have b2 : min |y| 1 ≤ 1 := min_le_right _ _
      rw [abs_le]; constructor <;> linarith
    rcases le_or_gt 1 (dist x y) with h | h
    · calc _ ≤ 1 := h4
        _ ≤ dist x y ^ (1 / p) := Real.one_le_rpow h hq0
    · rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | h0
      · rw [← h0] at h3 ⊢
        rw [Real.zero_rpow (by positivity)]
        exact h3
      · calc _ ≤ dist x y := h3
          _ = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist x y ^ (1 / p) :=
            Real.rpow_le_rpow_of_exponent_ge h0 h.le hq.le
  · exact integrable_dirac enorm_lt_top
  · exact integrable_dirac enorm_lt_top
  · have e1 : ∫ x, min |x| 1 ∂(Measure.dirac (1/2 : ℝ)) = 1/2 := by
      rw [integral_dirac' _ _ hf.stronglyMeasurable]
      have : |(1/2 : ℝ)| = 1/2 := abs_of_pos (by norm_num)
      rw [this]; exact min_eq_left (by norm_num)
    have e2 : ∫ x, min |x| 1 ∂(Measure.dirac (0 : ℝ)) = 0 := by
      rw [integral_dirac' _ _ hf.stronglyMeasurable]; simp
    rw [e1, e2]
    have hlt : ((1/2 : ℝ)) ^ p < 1/2 := by
      have := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2) (by norm_num) hp
      simpa using this
    have hc : (Measure.dirac ((1/2 : ℝ), (0 : ℝ))).map Prod.fst = Measure.dirac (1/2 : ℝ) ∧
        (Measure.dirac ((1/2 : ℝ), (0 : ℝ))).map Prod.snd = Measure.dirac (0 : ℝ) := by
      constructor
      · exact Measure.map_dirac' measurable_fst _
      · exact Measure.map_dirac' measurable_snd _
    calc OMA.S_mo_386490.WpPow p (Measure.dirac (1/2 : ℝ)) (Measure.dirac 0)
        ≤ ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(Measure.dirac ((1/2 : ℝ), (0 : ℝ))) := by
          unfold OMA.S_mo_386490.WpPow
          exact iInf_le_of_le _ (iInf_le_of_le hc le_rfl)
      _ = ENNReal.ofReal ((1/2 : ℝ) ^ p) := by
          rw [lintegral_dirac' _ (by fun_prop)]
          simp [Real.dist_eq]
      _ < ENNReal.ofReal (1/2 - 0) := by
          rw [sub_zero]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hlt
