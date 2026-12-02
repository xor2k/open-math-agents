import OMAStatements.S_mo_386737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα hint
  set F : ℝ → ℝ := fun v => (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v) with hF
  have Fpos : ∀ v ∈ Set.Icc (0:ℝ) 1, 0 < F v := by
    intro v hv
    have : 0 < v + 1 := by linarith [hv.1]
    have : 0 < 2 * v + 1 := by linarith [hv.1]
    positivity
  have Fcont : ContinuousOn F (Set.Icc 0 1) := by
    apply ContinuousOn.mul
    apply ContinuousOn.mul
    · exact ContinuousOn.zpow₀ (by fun_prop) _ (fun v hv => Or.inl (by linarith [hv.1]))
    · exact ContinuousOn.zpow₀ (by fun_prop) _ (fun v hv => Or.inl (by linarith [hv.1]))
    · fun_prop
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc).exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) Fcont
  have c0 := Fpos m hm
  have hI : MeasureTheory.IntegrableOn
      (fun v : ℝ => (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v)) (Set.Ioo 0 1) :=
    hint.mono_set Set.Ioo_subset_Ioi_self
  have hJ : MeasureTheory.IntegrableOn (fun v : ℝ => F m * v ^ (-1:ℝ)) (Set.Ioo 0 1) := by
    refine hI.mono' ?_ ?_
    · exact (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
      have v0 := hv.1
      have hle : F m ≤ F v := hmin ⟨hv.1.le, hv.2.le⟩
      have hz : v ^ (-1:ℝ) ≤ v ^ α := by
        rw [Real.rpow_neg_one, ← zpow_neg_one]
        exact zpow_le_zpow_right_of_le_one₀ v0 hv.2.le hα
      have hp : 0 ≤ v ^ (-1:ℝ) := by positivity
      have hFv : F v * v ^ α = (v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v) := by
        simp only [hF]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hFv]
      calc F m * v ^ (-1:ℝ) ≤ F v * v ^ α :=
            mul_le_mul hle hz hp (Fpos v ⟨v0.le, hv.2.le⟩).le
        _ = _ := rfl
  have := (hJ.const_mul (F m)⁻¹)
  have h2 : MeasureTheory.IntegrableOn (fun v : ℝ => v ^ (-1:ℝ)) (Set.Ioo 0 1) := by
    refine MeasureTheory.IntegrableOn.congr_fun this (fun v _ => ?_) measurableSet_Ioo
    field_simp
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h2
  norm_num at h2
