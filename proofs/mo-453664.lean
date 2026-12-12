import OMAStatements.S_mo_453664

open MeasureTheory ProbabilityTheory Filter Topology Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453664.main) := by
  rintro ⟨R, hR, h⟩
  let t := R + 1
  have ht : 0 < t := by unfold t; linarith
  have hRt : R < t := lt_add_one R
  let μ := (gaussianReal 0 t.toNNReal).prod (gaussianReal 0 1)
  let U := Ioi (t + 1) ×ˢ Ioi (0 : ℝ)
  have hpos : 0 < (μ U).toReal := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top μ U)
    intro hz
    have ha := gaussianReal_absolutelyContinuous' 0 (Real.toNNReal_pos.mpr ht).ne'
    have hb := gaussianReal_absolutelyContinuous' 0 one_ne_zero
    exact ((isOpen_Ioi.prod isOpen_Ioi).measure_pos (volume.prod volume)
      (show U.Nonempty from ⟨(t + 1 + 1, 1), lt_add_one (t + 1), (zero_lt_one : (0 : ℝ) < 1)⟩)).ne'
      ((ha.prod hb) hz)
  let f := fun x : ℝ =>
    (2 * Real.pi) ^ (-(1 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * (x - t) *
      Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / t + (x - t) ^ 2))
  have hc : Continuous f := by unfold f; fun_prop
  have hle : (μ U).toReal ≤ f t := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (lt_add_one t))] with x hx hx'
    have hbound := h t (t + 1) t x hRt (lt_add_one _) hRt hx
    rw [add_sub_cancel_left, Real.toNNReal_one, mul_one, div_self ht.ne',
      one_mul, one_div (x - t), inv_inv, div_one] at hbound
    refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)) hbound
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change t + 1 < a at ha
    change 0 < b at hb
    change x < t + 1 at hx'
    exact ⟨((lt_add_one t).trans ha).le, ((hx'.trans ha).trans (lt_add_of_pos_right a hb)).le⟩
  exact hpos.not_ge (by simpa [f] using hle)
