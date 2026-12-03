import OMAStatements.S_mo_266771

open OMA.S_mo_266771
open MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hleft hright
  obtain ⟨rL, hrL, hL⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos
      (volume : Measure ℝ) (Y ∩ Set.Iio t) (hY.inter measurableSet_Iio) hleft)
  obtain ⟨rR, hrR, hR⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos
      (volume : Measure ℝ) (Y ∩ Set.Ioi t) (hY.inter measurableSet_Ioi) hright)
  obtain ⟨d, hd, hdmin⟩ := exists_between (lt_min hrL hrR)
  have hdL : d ∈ Metric.ball (0 : ℝ) rL := by
    apply Metric.mem_ball.mpr
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hd] using
      (lt_of_lt_of_le hdmin (min_le_left rL rR))
  have hdR : d ∈ Metric.ball (0 : ℝ) rR := by
    apply Metric.mem_ball.mpr
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hd] using
      (lt_of_lt_of_le hdmin (min_le_right rL rR))
  obtain ⟨y₂, hy₂, y₁, hy₁, hgapL⟩ := Set.mem_sub.mp (hL hdL)
  obtain ⟨y₄, hy₄, y₃, hy₃, hgapR⟩ := Set.mem_sub.mp (hR hdR)
  have h₂t : y₂ < t := hy₂.2
  have ht₃ : t < y₃ := hy₃.2
  refine ⟨y₁, hy₁.1, y₂, hy₂.1, y₃, hy₃.1, y₄, hy₄.1,
    ?_, lt_trans h₂t ht₃, ?_, hgapL.trans hgapR.symm⟩
  · exact sub_pos.mp (hgapL.symm ▸ hd)
  · exact sub_pos.mp (hgapR.symm ▸ hd)
